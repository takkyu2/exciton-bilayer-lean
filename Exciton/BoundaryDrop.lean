module

public import Exciton.Emission

/-! Graded transport of composite creators and annihilators at either boundary of an open string. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

variable {I : Type} [Fintype I] [DecidableEq I]
    {K A B D P F H R : Op I} {n m k : ℕ} {s t u M : ℝ} {x y z : I} {p : Bool}
    {f : Op I →ₗ[ℂ] ℂ} {S : I → Prop}

def Light (K : Op I) (S : I → Prop) (F : Op I) :=
  Emits K F ∧ Graded S F ∧ Cost K 0 F 10

theorem Light.offset (h : Light K S F) (a : ℝ) : Light (K+a • 1) S F :=
  ⟨h.1.offset _,h.2.1,h.2.2.change⟩

theorem Light.edge (h : Light K S F) (hm : Deep K f M) (he : Ends K f)
    {c : ℝ} (hb : Cost K t B c) : ‖f (F*B)‖ ≤ M * c / 1000 := by
  obtain ⟨z,hz,hd⟩ := h.1
  let W := exp ((1000 : ℝ) • K)
  let w := Complex.exp (-((↑(1000:ℝ):ℂ)*z))
  have hw : ‖w‖ ≤ 1/100000 := by
    unfold w
    rw [Complex.norm_exp,Complex.neg_re,Complex.re_ofReal_mul,Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by
      linarith [Real.add_one_le_exp (1000*z.re)])
  have h₁ := dissipation (by norm_num : (0:ℝ) ≤ 1000) (by linarith : 0 < z.re) hd
  have h₂ := hm.eval (h₁.mul hb)
  change ‖f ((W * F - w • (F * W)) * B)‖ ≤ _ at h₂
  rw [Matrix.sub_mul,Matrix.smul_mul,map_sub,map_smul,smul_eq_mul] at h₂
  have h₃ := (norm_le_norm_sub_add _ (w * f (F*W*B))).trans (add_le_add_left h₂ _)
  have h₄ := mul_le_mul hw (hm.eval ((h.2.2.mul (Cost.delay K (by norm_num : (0:ℝ) ≤ 1000))).mul hb))
    (norm_nonneg _) (by norm_num)
  rw [norm_mul] at h₃
  apply (he.left _).trans
  rw [← Matrix.mul_assoc]
  change 2 * ‖f (W * F * B)‖ ≤ _
  have hp := mul_nonneg hm.1 hb.1
  have hq := mul_nonneg hp (tail_pos z 1000).le
  linarith only [h₃,h₄,hp,hq]

theorem Light.pass (h : Light K S F) (hm : Deep K f M) {b c : ℝ}
    (hp : Cost K u P b) (ha : Bypass K S n s A) (hb : Cost K t B c) :
    ‖f (P * (A*F) * B)‖ ≤ M*b*2^n*c/16000 + ‖f (P * (F*A) * B)‖ := by
  obtain ⟨z,hz,hd⟩ := h.1
  obtain ⟨w,hw,hc⟩ := escape ha h.2.1 (by linarith : 0 < z.re) hd
  have he := hm.eval ((hp.mul hc).mul hb)
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.sub_mul,Matrix.smul_mul,map_sub,map_smul,
    smul_eq_mul] at he
  refine (norm_le_norm_sub_add _ (w * f (P * (F*A) * B))).trans ?_
  rw [norm_mul,hw]
  refine add_le_add (he.trans ?_)
    (mul_le_of_le_one_left (norm_nonneg _) (tail_le ha.nonneg (by linarith : 0 < z.re)))
  have h₁ := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hm.1 hp.1)
    (by positivity : (0:ℝ) ≤ 2^n)) hb.1) (tail_pos z s).le
  linarith only [h₁]

theorem Light.left (h : Light K S F) (hm : Deep K f M) (he : Ends K f)
    {c : ℝ} (ha : Bypass K S n s A) (hb : Cost K t B c) :
    ‖f (A*F*B)‖ ≤ M*2^n*c/500 := by
  have ht := h.pass hm Cost.one ha hb
  rw [one_mul,one_mul,Matrix.mul_assoc F] at ht
  have hh := h.edge hm he (ha.word.cost.mul hb)
  have hp := mul_nonneg (mul_nonneg hm.1 (by positivity : (0:ℝ) ≤ 2^n)) hb.1
  linarith only [ht,hh,hp]

def Drops (K : Op I) (S : I → Prop) (F : Op I) := Light Kᵀ S Fᵀ

theorem Drops.right (h : Drops K S F) (hm : Deep K f M) (he : Ends K f)
    (hb : Bypass K S m t B) (ha : Word K n s A) :
    ‖f (A*F*B)‖ ≤ M*2^m*2^n/500 := by
  have ht := Light.left h hm.turn he.turn hb.turn ha.turn.word.cost
  simpa only [flip_apply,transpose_mul,transpose_transpose,Matrix.mul_assoc] using ht

theorem Drops.pass (h : Drops K S F) (hm : Deep K f M) (hp : Word K k u P)
    (ha : Bypass K S n s A) (hb : Word K m t B) :
    ‖f (P*F*A*B)‖ ≤ M*2^m*2^n*2^k/16000 + ‖f (P*A*F*B)‖ := by
  have ht := Light.pass h hm.turn hb.turn.word.cost ha.turn hp.turn.word.cost
  simpa only [flip_apply,transpose_mul,transpose_transpose,Matrix.mul_assoc] using ht

end Exciton.Cold
