module

public import Exciton.Slide

/-! Move a creator up to its next same-mode field. All other fields anticommute, and the errors telescope across arbitrary time spacings. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

variable {I : Type} [Fintype I] [DecidableEq I]
    {K A B : Op I} {n m : ℕ} {s t β M : ℝ} {x : I} {z : ℂ}

def Low (K : Op I) := ∀ x : I, ∃ z : ℂ, 1/100 ≤ z.re ∧
  Cost K 0 (defect K (bit x true) z) (z.re/16)

def Gap (K : Op I) := Low K ∧ Low Kᵀ

theorem Gap.turn (h : Gap K) : Gap Kᵀ := ⟨h.2,by simpa using h.1⟩

theorem sweep (h : Clean K x n s A) (hz : 0 < z.re)
    (hd : Cost K 0 (defect K (bit x true) z) (z.re/16)) :
    ∃ w : ℂ, ‖w‖ = tailFactor z s ∧
      Cost K s (A * bit x true - w • (bit x true * A)) (2^n * ((1 - tailFactor z s)/16)) := by
  induction h with
  | delay t ht =>
    refine ⟨Complex.exp (-(↑t * z)),by simp [Complex.norm_exp,tailFactor],?_⟩
    simpa using dissipate K _ ht hz hd
  | leaf y p hy =>
    refine ⟨-1,by simp [tailFactor],?_⟩
    simp only [tailFactor,zero_mul,neg_zero,Real.exp_zero,sub_self,zero_div,mul_zero,
      neg_one_smul,sub_neg_eq_add,bit_cross hy]
    exact Cost.zero
  | @mul i j u v X Y hx hy ih ik =>
    obtain ⟨a,ha,ha'⟩ := ih
    obtain ⟨b,hb,hb'⟩ := ik
    refine ⟨b*a,by rw [norm_mul,ha,hb,tail_mul,mul_comm],?_⟩
    have he := (hx.word.cost.mul hb').add ((ha'.mul hy.word.cost).smul b)
    have hm : X * (Y * bit x true - b • (bit x true * Y)) +
        b • ((X * bit x true - a • (bit x true * X)) * Y) =
        X * Y * bit x true - (b*a) • (bit x true * (X*Y)) := by
      simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
        Matrix.mul_assoc,smul_sub,smul_smul]
      abel
    rw [hm,hb] at he
    exact he.mono (by rw [tail_mul,pow_add]; exact le_of_eq (by ring))


theorem slide_trace (hg : Low K) (hm : Envelope K β M)
    (ha : Clean K x n s A) (hb : Word K m t B) (he : s + t = β) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ (1000 ≤ s → r ≤ 1/8) ∧
      ‖(A * bit x true * B).trace‖ ≤
        M * 2^(n+m) / 16 + r * ‖(bit x true * A * B).trace‖ := by
  obtain ⟨z,hz,hd⟩ := hg x
  have hp : 0 < z.re := by linarith
  obtain ⟨w,hw,hc⟩ := sweep ha hp hd
  refine ⟨tailFactor z s,(tail_pos ..).le,tail_le ha.nonneg hp,?_,?_⟩
  · intro hs
    rw [tailFactor,Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by
      nlinarith [Real.add_one_le_exp (s * z.re)])
  have ht := hc.mul hb.cost
  rw [he,Matrix.sub_mul,Matrix.smul_mul] at ht
  have hf := ht.trace hm
  rw [trace_sub,trace_smul,smul_eq_mul] at hf
  refine (norm_le_norm_sub_add _ (w * (bit x true * A * B).trace)).trans ?_
  rw [norm_mul,hw]
  refine add_le_add_left (hf.trans ?_) _
  rw [pow_add]
  have h₁ : M * (2^n * ((1-tailFactor z s)/16) * 2^m) =
      M * (2^n*2^m)/16 - M*(2^n*2^m)*tailFactor z s/16 := by ring
  rw [h₁]
  exact sub_le_self _ (by have := hm.1; have := tail_pos z s; positivity)

end Exciton.Cold
