module

public import Exciton.PeriodTest

/-! A nonzero period obstructs similarity by a matrix commuting with the densities. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Winding

open Filter Topology Spread Weak Magnet
open scoped ContDiff ComplexOrder ComplexConjugate Kronecker
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {g : Net X E}
    {m : ℕ} {U β : ℝ} {A : E → ℝ} {x y z : X} {e : E} {a b : ℝ}
open EdgeLimit

variable {V : Mat (Fixed X m)}

theorem skip_cost (he : (centeredDrift (-drift g m U 0) (Cold.groundEnergy g m U 0 0)) * V -
          V * (centeredDrift (-drift g m U 0) (Cold.groundEnergy g m U 0 0)) =
          deriv (track g m U A) 0 + deriv (track g m U A) 0) :
    tangentBy ((-1/2:ℝ) • V) (path g m U A) := by
  let K := path g m U A
  have hk := ((path_smooth g m U A).differentiable (by simp) 0).hasDerivAt
  have h₁ : deriv (track g m U A) 0 = -deriv K 0 := hk.neg.deriv
  have h₀ : K 0 = drift g m U 0 := by simp [K,path]
  rw [h₁] at he
  simp only [centeredDrift,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.mul_one,Matrix.one_mul,Matrix.neg_mul,Matrix.mul_neg,← h₀] at he
  have hx : V * K 0 - K 0 * V = -deriv K 0 + -deriv K 0 := by
    rw [← he]
    abel
  change HasDerivAt K _ 0
  rw [Matrix.smul_mul,Matrix.mul_smul,← smul_sub,hx]
  have ht : (-1/2:ℝ) • (-deriv K 0 + -deriv K 0) = deriv K 0 := by module
  rw [ht]
  exact hk

theorem period_jump (hm : 0 < m) (hv : m < Fintype.card X)
    (hc : CircuitTest g m U A) (hn : ∀ x, observations X m x * V = V * observations X m x)
    (he : tangentBy V (path g m U A)) : False := by
  obtain ⟨x,y,hxy,a,ha,ht⟩ := hc
  let D := O m x x - O m y y
  have hd : V * D - D * V = 0 := by
    change V * (observations X m x - observations X m y) -
      (observations X m x - observations X m y) * V = 0
    rw [Matrix.mul_sub,Matrix.sub_mul,hn,hn,sub_self]
  have hh : (a * Complex.I) • D = V * (mark a 0 • D) - (mark a 0 • D) * V :=
    ((mark_deriv a).smul_const D).unique (ht.tangent he hn)
  rw [show mark a 0 = 1 from by simp [mark],one_smul,hd] at hh
  exact (smul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr ha) Complex.I_ne_zero)
    (unequal hm hv hxy)) hh


end Winding

end Exciton
