module

public import Exciton.ZeroFree

/-! Open imaginary-time words. Two low-energy endpoints absorb a short extra evolution at bounded cost. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

variable {I : Type} [Fintype I] [DecidableEq I]
    {K A B D P : Op I} {n m k : ℕ} {s t u M : ℝ} {x : I} {f : Op I →ₗ[ℂ] ℂ}

def Deep (K : Op I) (f : Op I →ₗ[ℂ] ℂ) (M : ℝ) :=
  0 ≤ M ∧ ∀ n s A, Word K n s A → ‖f A‖ ≤ M * 2^n

structure Ends (K : Op I) (f : Op I →ₗ[ℂ] ℂ) : Prop where
  empty : ∀ t : ℝ, f (exp (t • K)) = 0
  left : ∀ A, ‖f A‖ ≤ 2 * ‖f (exp ((1000 : ℝ) • K) * A)‖
  right : ∀ A, ‖f A‖ ≤ 2 * ‖f (A * exp ((1000 : ℝ) • K))‖

def flip (f : Op I →ₗ[ℂ] ℂ) :=
  f.comp (Matrix.transposeLinearEquiv (Finset I) (Finset I) ℂ ℂ).toLinearMap

omit [Fintype I] [DecidableEq I] in
theorem flip_apply (f : Op I →ₗ[ℂ] ℂ) (A : Op I) : flip f A = f Aᵀ := rfl

theorem Deep.turn (h : Deep K f M) : Deep Kᵀ (flip f) M := by
  refine ⟨h.1,fun n s A ha => ?_⟩
  have ht := ha.turn.word
  rw [transpose_transpose] at ht
  exact h.2 _ _ _ ht

theorem Ends.turn (h : Ends K f) : Ends Kᵀ (flip f) := by
  have he (t : ℝ) : (exp (t • Kᵀ))ᵀ = exp (t • K) := by
    rw [← Matrix.exp_transpose,transpose_smul,transpose_transpose]
  constructor
  · intro t; rw [flip_apply,he,h.empty]
  · intro A; rw [flip_apply,flip_apply,transpose_mul,he]; exact h.right _
  intro A; rw [flip_apply,flip_apply,transpose_mul,he]; exact h.left _

theorem Deep.eval {a : ℝ} (hm : Deep K f M) (h : Cost K s A a) : ‖f A‖ ≤ M*a :=
  h.2 f M hm.1 fun _ _ h' => hm.2 _ _ _ h'

theorem Deep.slide (hm : Deep K f M) (hg : Low K)
    (hp : Word K k u P) (ha : Clean K x n s A) (hb : Word K m t B) :
    ‖f (P * (A * bit x true) * B)‖ ≤
      M * 2^(k+n+m) / 16 + ‖f (P * (bit x true * A) * B)‖ := by
  obtain ⟨z,hz,hd⟩ := hg x
  have hz' : 0 < z.re := by linarith
  obtain ⟨w,hw,hc⟩ := sweep ha hz' hd
  have he := hm.eval ((hp.cost.mul hc).mul hb.cost)
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.sub_mul,Matrix.smul_mul,map_sub,map_smul,
    smul_eq_mul] at he
  refine (norm_le_norm_sub_add _ (w * f (P * (bit x true * A) * B))).trans ?_
  rw [norm_mul,hw]
  refine add_le_add (he.trans ?_) (mul_le_of_le_one_left (norm_nonneg _) (tail_le ha.nonneg hz'))
  rw [pow_add,pow_add]
  have h' := hm.1
  have h₁ : 0 ≤ M * 2^k * 2^n * 2^m * tailFactor z s :=
    mul_nonneg (by positivity) (tail_pos ..).le
  linarith only [h₁]

theorem Deep.boundary (hm : Deep K f M) (hg : Low K) (he : Ends K f)
    (ha : Word K n s A) (x : I) :
    ‖f (bit x true * A)‖ ≤ M * 2^n * (5/8) := by
  obtain ⟨z,hz,hd⟩ := hg x
  let S := exp ((1000 : ℝ) • K)
  let w := Complex.exp (-((↑(1000:ℝ):ℂ)*z))
  have hw : ‖w‖ ≤ 1/8 := by
    simp only [w,Complex.norm_exp,Complex.neg_re,Complex.re_ofReal_mul,Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by
      linarith [Real.add_one_le_exp (1000*z.re)])
  have h₁ := dissipate K (bit x true) (by norm_num : (0:ℝ) ≤ 1000) (by linarith : 0 < z.re) hd
  have h₂ := hm.eval (h₁.mul ha.cost)
  change ‖f ((S * bit x true - w • (bit x true * S)) * A)‖ ≤ _ at h₂
  rw [Matrix.sub_mul,Matrix.smul_mul,map_sub,map_smul,smul_eq_mul] at h₂
  have h₃ := (norm_le_norm_sub_add _ (w*f (bit x true * S * A))).trans
    (add_le_add_left h₂ _)
  have hs : Word K 0 1000 S := .delay _ (by norm_num)
  have h₄ := mul_le_mul hw (hm.2 _ _ _ ((hs.left x true).mul ha)) (norm_nonneg _) (by norm_num)
  rw [norm_mul] at h₃
  rw [pow_add] at h₄
  apply (he.left _).trans
  rw [← Matrix.mul_assoc]
  have h₅ : 0 ≤ M * 2^n * tailFactor z 1000 :=
    mul_nonneg (mul_nonneg hm.1 (by positivity)) (tail_pos ..).le
  change 2 * ‖f (S * bit x true * A)‖ ≤ _
  linarith only [h₃,h₄,h₅]

end Exciton.Cold
