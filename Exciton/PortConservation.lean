module

public import Exciton.KeepSecond

/-! Exact number conservation of the spin network from the microscopic number block commutator. -/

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
variable {δ ϕ : ι → ℝ}

theorem block_right (u v : D.Config) (hne : D.filling v ≠ D.filling u) :
    D.spinUnit u v * (slot (D.filling u) * (slot (D.filling u))ᴴ : Mat (Fock Z)) = 0 := by
  have he := D.canonical_unit (D.filling u) v u
  rw [ite_eq_right hne] at he
  have ht := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul,conjTranspose_zero,conjTranspose_mul,conjTranspose_conjTranspose,
    spinUnit,D.units_star] at ht
  exact ht

theorem network_conserves (h : Routed D.label G g α) (hd : D.Phases G g α θ δ ϕ) :
    Conserves D.filling (D.network G g α δ ϕ) := by
  intro v u he
  let H := ∑ i, D.second G (bundle α g θ) i
  let P : Mat (Fock Z) := numberBlock Z (D.filling u)
  have hc : Commute H P :=
    Commute.sum_left _ _ _ fun i _ => D.keep_second G _ (keep_bundle _ α g θ) i
  have hs : P * D.spinUnit u v = D.spinUnit u v := by
    exact (D.canonical_unit (D.filling u) u v).trans (ite_eq_left rfl)
  by_contra hne
  apply he
  rw [← (D.cluster_action h hd).trace]
  change (H * D.spinUnit u v).trace = 0
  calc
    _ = (H * (P * D.spinUnit u v)).trace := by rw [hs]
    _ = 0 := by rw [← Matrix.mul_assoc,hc.eq,Matrix.mul_assoc,Matrix.trace_mul_comm,
      Matrix.mul_assoc,show D.spinUnit u v * P = 0 from D.block_right u v hne,
      Matrix.mul_zero,Matrix.trace_zero]

end Layout

end Embed

end Exciton
