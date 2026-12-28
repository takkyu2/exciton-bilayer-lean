module

public import Exciton.RemoveSite

/-! The physical electron number commutes separately with the exchange part and each unperturbed energy. -/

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
open Defect
variable {m k : ℕ} {ν η : ℝ}
variable {w x : ℝ} {V : ι → Mat (Fock Z)}

omit [Fintype ι] in
theorem bundle_count (α : R → ι) (g : Net Z R) (θ : R → ℝ) (i : ι) :
    Commute (levels (electrons Z)) (bundle α g θ i) := by
  have hh (z z' : Z) : Commute (levels (electrons Z)) (bondOp z z') := by
    have ht : Conserves Finset.card (singleHop z z') := fun _ _ => singleHop_preserves
    rw [electrons_matrix]
    exact (counts_comm _ ((ht.cross (.one _)).add ((Conserves.one _).cross ht)) _).symm
  exact comm_bundle (fun _ _ => hh _ _) (fun _ _ => hh _ _) _

omit [DecidableEq T] in
theorem energy_count (a : T) : Commute (levels (electrons Z)) (D.A a) := by
  rw [electrons_matrix,← D.sizes]
  exact Commute.sum_left _ _ _ fun _ _ => (D.energy_size _ _ _).symm

theorem active_count (G : Links T ι) (α : R → ι) (g : Net Z R) (θ : R → ℝ) (w x : ℝ) :
    Commute (D.active G (bundle α g θ) w x) (levels (electrons Z)) := by
  apply Commute.symm
  unfold active total gain
  refine Commute.add_right ((Commute.sum_right _ _ _ fun _ _ => D.energy_count _).smul_right _)
    ((Commute.sum_right _ _ _ ?_).smul_right _)
  intro i _
  exact D.second_comm G _ i ((D.energy_count _).add_right (D.energy_count _)) (bundle_count _ _ _ _)

theorem penalty_slot (m : ℕ) (ν : ℝ) :
    Through (slot m) (tax (electrons Z) m ν) 0 := by
  rw [Through,Matrix.mul_zero]
  ext i j
  rw [tax,levels,diagonal_mul]
  by_cases he : i = embed m j
  · subst i
    simp [electrons,embed,j.1.property]
  simp [slot,he]

end Layout


end Embed

end Exciton
