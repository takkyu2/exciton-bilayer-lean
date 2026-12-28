module

public import Exciton.HelixUnit

/-! Invariance of the tagged thermal matrix for arbitrary microscopic twists. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Helix
open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate Kronecker
open Coupled

variable {T Z R ι : Type} [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z]
    [Fintype R] [Fintype ι] [DecidableEq ι] {U : ℝ}
variable (D : Layout T Z U) (z : ℂ)

open Layout

open Defect

omit [DecidableEq T] in
theorem invariant (α : R → ι) (g : Net Z R) (θ : R → ℝ) (β t : ℝ) (m : ℕ) (u v : ℂ) :
    let H := exp (D.thermal (bundle α g θ) β t)
    roll tally z (tagged Z m u v) = tagged Z m u v ∧ roll tally z H = H := by
  intro H
  constructor
  · rw [tag_entries]
    refine fixed (fun i j h => ?_) z
    by_cases e : i=j
    · rw [e]
    simp [e] at h
  have hh : Commute (populationSource Z 1 0) H :=
    (D.source_thermal α g θ β t _ _).exp_right
  rw [population_entries] at hh
  refine fixed (fun i j h => ?_) z
  have ht := congrArg (fun A : Mat (Fock Z) => A i j) hh.eq
  simp only [diagonal_mul,mul_diagonal,zero_mul,one_mul,add_zero,
    mul_comm (H i j)] at ht
  have hs := sub_left_inj.mp (mul_right_cancel₀ h ht)
  exact_mod_cast hs

end Helix

end Exciton
