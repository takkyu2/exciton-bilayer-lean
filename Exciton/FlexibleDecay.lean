module

public import Exciton.Aperture

/-! Exponential clustering from canonical partition function stability under amplitude changes. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Weak
set_option backward.isDefEq.respectTransparency false

open Expansion
open scoped ComplexConjugate Kronecker
variable {X E Y : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    {g : Net X E} {Ω I T : Finset E} {m d n C Δ : ℕ} {U β b t x : ℝ} {A B : E → ℝ}
    {a : X → Y} {z : ℂ} {y : E → ℂ} {f f' : E → ℝ}


theorem Flexible.cluster {x y : X} {d : Y → ℕ} (hg : Proper g) (hm : m ≤ Fintype.card X)
    (ha : Internal g a Ω) (hi : Incidence g a Ω Δ)
    (h : Flexible g Ω m U β (radius (2*Δ)) (cost (2*Δ)))
    (hd : Lipschitz g a d Ω) (hx : d (a x) = 0) :
    ‖G g m U β 0 x y‖ ≤ 27 / 2 ^ d (a y) := by
  let _ := fixed_nonempty hm
  let W := matrix g m U β 0 0 0
  let V := bond g m β 0 0 0
  let L := block m (exciton x * (exciton y)ᴴ)
  let f := moment Ω W V (fun _ => L)
  have he : W = (-β) • H g m U 0 0 := matrix_zero hg ..
  have hz := Z_pos g hm U β 0 0
  have hc : Control (mixed (fun S => f (mask S))) Ω
      (Real.exp 1 * Z g m U β 0 0) (2*Δ) := by
    have ha' : Aperture g Ω m U β 0 0 0 (2*Δ) := by
      intro y hy
      rw [sub_self]
      exact Bound.zero.mono zero_le_one
    simpa only [one_mul] using h.control (obs := fun _ => L) hg hm ha' zero_le_one
      (fun _ _ => differentiable_const _) (fun _ _ => excitation_bound m x y)
  have ht := long_only (touches_degree hi (a x)) hc (mul_nonneg (Real.exp_pos _).le hz.le)
    (d (a y)) (fun S hS hs => absent hS ha hd hx hs m U β 0 0 0)
  have hf : f (mask Ω) = (heat g m U β 0 0 * L).trace := by
    rw [show f = moment Ω W V (fun _ => L) from rfl,moment,active_full,he]
    rfl
  rw [hf] at ht
  rw [G,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz,div_le_iff₀ hz]
  refine ht.trans ?_
  have h₁ : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  rw [div_mul_eq_mul_div,← mul_assoc 9]
  gcongr
  linarith

end Exciton.Weak
