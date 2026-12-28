module

public import Exciton.SquallGap

/-! Control the total second moment including the last unresolved charge. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {I J : Type} [Fintype I] [Fintype J] {o : I}
    {r : I × (J → ℤ) → E} {b : I → ℝ} {θ : I → J → ℝ} {c₀ : I → J → ℤ}


omit [Fintype I] [InnerProductSpace ℝ E] in
theorem Gap.point (h : Gap o r b θ) (hf : Far o r b c₀) (z : I × (J → ℤ)) :
    Real.exp (b z.1) * remnant (r z) ≤
      8 * Real.exp (-32) * decay (z.2 - c₀ z.1) := by
  by_cases hz : z = (o,0)
  · subst z
    rw [h.zero,remnant,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero]
    unfold decay
    positivity
  refine (mul_le_mul_of_nonneg_left (remnant_bound _) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm,← Real.exp_add,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_decay _) (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [hf.2 z hz]

theorem exp_32 : Real.exp (-32) ≤ (1/2:ℝ)^32 := by
  have he : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp 1])
  have hh := pow_le_pow_left₀ (Real.exp_pos _).le he 32
  rw [← Real.exp_nat_mul] at hh
  norm_num at hh ⊢
  exact hh

omit [InnerProductSpace ℝ E] in
theorem Gap.moment (h : Gap o r b θ) (hi : Fintype.card I ≤ 3) (hj : Fintype.card J ≤ 3) :
    ∃ m, HasSum (fun z => Real.exp (b z.1) * remnant (r z)) m ∧ m ≤ 1/96 := by
  obtain ⟨c,hc⟩ := h.far
  obtain ⟨m,hm,hm'⟩ := has_decay c (by positivity : 0 ≤ 8*Real.exp (-32))
    (fun z => show 0 ≤ Real.exp (b z.1) * remnant (r z) by unfold remnant; positivity)
    (h.point hc)
  have h₁ : (Fintype.card I : ℝ) ≤ 3 := by exact_mod_cast hi
  have h₂ : (4:ℝ)^Fintype.card J ≤ 4^3 :=
    pow_le_pow_right₀ (by norm_num) hj
  refine ⟨m,hm,hm'.trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left exp_32 (by norm_num))
    (mul_le_mul h₁ h₂ (by positivity) (by norm_num)) (by positivity) (by positivity)).trans ?_)⟩
  norm_num


end Exciton.Glaze
