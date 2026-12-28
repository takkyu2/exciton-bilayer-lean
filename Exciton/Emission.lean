module

public import Exciton.Complete

/-! One local excitation may be a composite of several fermions. Moving it through a disjoint string has bounded error. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

variable {I : Type} [Fintype I] [DecidableEq I]
    {K A B D P F H R : Op I} {n m k : ℕ} {s t u M : ℝ} {x y z : I} {p : Bool}
    {f : Op I →ₗ[ℂ] ℂ} {S : I → Prop}

def Emits (K A : Op I) := ∃ z : ℂ, 100 ≤ z.re ∧ Cost K 0 (defect K A z) (z.re/16000)

def Graded (S : I → Prop) (A : Op I) :=
  ∀ y p, ¬ S y → ∃ w : ℂ, ‖w‖ = 1 ∧ bit y p * A = w • (A * bit y p)

abbrev Bypass (K : Op I) (S : I → Prop) := Run K (fun y _ => ¬ S y)

theorem Emits.offset (h : Emits K A) (a : ℝ) : Emits (K + a • 1) A := by
  obtain ⟨z,hz,hd⟩ := h
  refine ⟨z,hz,?_⟩
  have he : defect (K+a • 1) A z = defect K A z := by
    rw [defect,defect,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,
      mul_one,add_sub_add_right_eq_sub]
  rw [he]
  exact hd.change

theorem Graded.mul (ha : Graded S A) (hb : Graded S B) : Graded S (A*B) := by
  intro i p hi
  obtain ⟨a,ha,he⟩ := ha i p hi
  obtain ⟨b,hb,hk⟩ := hb i p hi
  refine ⟨a*b,by rw [norm_mul,ha,hb,one_mul],?_⟩
  rw [← Matrix.mul_assoc,he,Matrix.smul_mul,Matrix.mul_assoc,hk,Matrix.mul_smul,
    smul_smul,Matrix.mul_assoc]

theorem Graded.bit (hx : S x) (p : Bool) : Graded S (Exciton.bit x p) := by
  intro y q hy
  refine ⟨-1,by simp,?_⟩
  rw [neg_one_smul]
  exact eq_neg_of_add_eq_zero_left (bit_cross (show y ≠ x by rintro rfl; contradiction) q p)

theorem dissipation {z : ℂ} (hs : 0 ≤ s) (hz : 0 < z.re)
    (hd : Cost K 0 (defect K F z) (z.re/16000)) :
    Cost K s (exp (s • K) * F - Complex.exp (-(↑s * z)) • (F * exp (s • K)))
      ((1 - tailFactor z s) / 16000) := by
  have hc : Cost K 0 (defect K ((1000:ℂ) • F) z) (z.re/16) := by
    rw [defect,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,smul_comm z,← smul_add]
    exact (hd.smul _).mono (by norm_num; linarith)
  have ht := (dissipate K _ hs hz hc).smul ((1000:ℂ)⁻¹)
  rw [Matrix.mul_smul,Matrix.smul_mul,smul_comm (Complex.exp _),← smul_sub,inv_smul_smul₀
    (by norm_num : (1000:ℂ) ≠ 0)] at ht
  exact ht.mono (by norm_num; linarith)

theorem escape {z : ℂ} (h : Bypass K S n s A) (hc : Graded S F) (hz : 0 < z.re)
    (hd : Cost K 0 (defect K F z) (z.re/16000)) :
    ∃ w : ℂ, ‖w‖ = tailFactor z s ∧
      Cost K s (A * F - w • (F * A)) (2^n * ((1 - tailFactor z s)/16000)) := by
  induction h with
  | delay t ht =>
    refine ⟨Complex.exp (-(↑t * z)),by simp [Complex.norm_exp,tailFactor],?_⟩
    simpa using dissipation ht hz hd
  | leaf y p hy =>
    obtain ⟨w,hw,he⟩ := hc y p hy
    exact ⟨w,by simpa [tailFactor] using hw,by rw [he,sub_self]; simpa [tailFactor] using (Cost.zero (K:=K) (s:=0))⟩
  | @mul i j u v X Y hx hy ih ik =>
    obtain ⟨a,ha,ha'⟩ := ih
    obtain ⟨b,hb,hb'⟩ := ik
    have he := (hx.word.cost.mul hb').add ((ha'.mul hy.word.cost).smul b)
    have hm : X * (Y * F - b • (F * Y)) +
        b • ((X * F - a • (F * X)) * Y) = X * Y * F - (b*a) • (F * (X*Y)) := by
      simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
        Matrix.mul_assoc,smul_sub,smul_smul]
      abel
    rw [hm,hb] at he
    exact ⟨b*a,by rw [norm_mul,ha,hb,tail_mul,mul_comm],
      he.mono (by rw [tail_mul,pow_add]; exact le_of_eq (by ring))⟩

end Exciton.Cold
