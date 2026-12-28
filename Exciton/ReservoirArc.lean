module

public import Exciton.ReservoirRead
public import Exciton.ReservoirPeriod

/-! A central-period estimate keeps the tower and all other components away from zero. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Reservoir

open Filter Topology
open Coupled Desk Magnet
open scoped ComplexOrder ComplexConjugate
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E]
  {A : Mat X} {i j : X} {a t g v b u ε c : ℝ} {n : ℕ} {z : ℂ} {D : Data} {f : X → ℝ}
variable {T : Type} [Fintype T] {f₀ : T → Data} {δ : ℝ}

theorem Data.on_axis (D : Data) (t u : ℝ) : ‖D.centeredExp t (u*Complex.I)‖ ≤ 1 := by
  refine (D.norm_le ..).trans_eq ?_
  simp [D.sum_prob]

theorem Data.on_bulk (D : Data) (f : T → Data) (t u : ℝ) :
    ‖transform D f t (u*Complex.I)‖ ≤ ‖D.centeredExp t (u*Complex.I)‖ := by
  rw [transform,norm_mul,norm_prod]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => (f i).on_axis ..))

theorem axis_exp (u : ℝ) : ‖Complex.exp ((u*Complex.I)^2 / 4)‖ = Real.exp (-(u^2)/4) := by
  rw [Complex.norm_exp,mul_pow,Complex.I_sq,mul_neg_one]
  congr 1
  simp [← Complex.ofReal_pow]

theorem Period.anchor (h : Period D f₀ t c ε) (hu : |u| * width f₀ t ≤ c) :
    Real.exp (-(c^2)/4) - ε ≤ ‖transform D f₀ t (u*Complex.I)‖ := by
  have hw := zero_lt_one.trans_le h.1
  let v := u * width f₀ t
  have hv : |v| ≤ c := by simpa [v,abs_mul,abs_of_pos hw] using hu
  have hv' : ‖(v:ℂ)*Complex.I‖ ≤ c := by simpa [norm_mul] using hv
  have hh := h.2.1 _ hv'
  have hq : (v:ℂ)*Complex.I / width f₀ t = (u:ℂ)*Complex.I := by
    unfold v
    rw [Complex.ofReal_mul]
    field_simp
  rw [normalized,hq,norm_sub_rev] at hh
  have hn := norm_le_norm_sub_add (Complex.exp (((v:ℂ)*Complex.I)^2/4))
    (transform D f₀ t (u*Complex.I))
  rw [axis_exp] at hn
  have he : Real.exp (-(c^2)/4) ≤ Real.exp (-(v^2)/4) := by
    rw [Real.exp_le_exp]
    nlinarith [sq_le_sq.mpr (hv.trans (le_abs_self c))]
  linarith

theorem Period.core (h : Period D f₀ t c ε) (hu : |u| * width f₀ t ≤ c) :
    Real.exp (-(c^2)/4) - ε ≤ ‖D.centeredExp t (u*Complex.I)‖ :=
  (h.anchor hu).trans (D.on_bulk ..)

end Reservoir

end Exciton
