module

public import Exciton.SpinTransfer

/-! The projected spin trace in the microscopic canonical sector is an exact finite sum. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β : ℝ}
variable {π : Z → T} {G : Links T ι} {g : Net Z R} {a : T} {i j : ι}
    {α : R → ι} {r : R} {θ : R → ℝ} {S : Mat (Finset Z)} {W : Mat (Fock Z)}

namespace Layout
variable (D : Layout T Z U)
variable {c : T}
variable {s : Finset T}
variable {M N : Mat (Fock Z)} {H H' : Mat D.Config}

def selected (m : ℕ) := univ.filter (fun u : D.Config => D.filling u = m)

def low (m : ℕ) := ∑ u ∈ D.selected m, D.spinUnit u u

def spinZ (m : ℕ) (H : Mat D.Config) (x : ℝ) :=
  (∑ u ∈ D.selected m, exp ((-x) • H) u u).re

theorem low_cut (m : ℕ) : Cut (D.low m) := by
  constructor
  · rw [IsHermitian,low,conjTranspose_sum]
    exact sum_congr rfl fun u _ => D.units_star _ u u
  rw [low,Matrix.sum_mul]
  refine sum_congr rfl fun u hu => ?_
  rw [Matrix.mul_sum]
  simp [D.spin_mul,hu]

theorem low_in (m : ℕ) :
    (slot m * (slot m)ᴴ : Mat (Fock Z)) * D.low m = D.low m := by
  rw [low,Matrix.mul_sum]
  exact sum_congr rfl fun u hu => (D.canonical_unit m u u).trans (ite_eq_left (mem_filter.mp hu).2)

variable {D}

theorem MovesAs.low_trace (h : D.MovesAs M H) (m : ℕ) (β : ℝ) :
    (exp ((-β) • M) * D.low m).trace.re = D.spinZ m H β := by
  rw [low,Matrix.mul_sum,trace_sum]
  exact congrArg Complex.re (sum_congr rfl fun u _ => (h.heat β).trace u u)

end Layout


end Embed

end Exciton
