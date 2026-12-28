module

public import Exciton.SplitOff

/-! Forcing arbitrary selected islands into their exact low subspaces. -/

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

omit [Fintype T] [DecidableEq T] in
theorem proj_commute (a c : T) : Commute (D.P a) (D.P c) :=
  (D.base a).well.projection_commutes
    ((D.base c).well.projection_commutes (D.commuting c a)).symm

def force (s : Finset T) :=
  s.noncommProd D.P (fun _ _ _ _ _ => D.proj_commute _ _)

omit [Fintype T] [DecidableEq T] in
theorem force_empty : D.force ∅ = 1 := noncommProd_empty _ _

omit [Fintype T] [DecidableEq T] in
theorem force_comm (h : ∀ a ∈ s, Commute M (D.P a)) : Commute M (D.force s) :=
  noncommProd_induction s _ _ (Commute M) (fun _ _ h k => h.mul_right k) (.one_right _) h

omit [Fintype T] in
theorem force_insert (ha : a ∉ s) : D.force (insert a s) = D.force s * D.P a := by
  unfold force
  rw [noncommProd_insert_of_notMem _ _ _ _ ha]
  exact (D.force_comm (s:=s) fun _ _ => D.proj_commute a _).eq

omit [Fintype T] in
theorem force_cut (s : Finset T) : Cut (D.force s) := by
  induction s using Finset.induction_on with
  | empty => rw [D.force_empty]; exact ⟨by simp [IsHermitian],by simp⟩
  | @insert a s ha ih =>
    rw [D.force_insert ha]
    exact ih.joint (D.base a).well.cut (D.force_comm fun _ _ => D.proj_commute _ _).symm

omit [Fintype T] in
theorem forced (ha : a ∈ s) : D.P a * D.force s = D.force s := by
  have he : D.force s = D.P a * D.force (s.erase a) :=
    (mul_noncommProd_erase s ha _ _).symm
  rw [he,← Matrix.mul_assoc,(D.base a).well.cut.square]

omit [Fintype T] [DecidableEq T] in
theorem outside_force (ha : a ∉ s) (V : Mat (Fock (D.piece a).X)) :
    Commute (ship (D.piece a).injective V) (D.force s) := by
  apply D.force_comm
  intro c hc
  rw [← D.unit_proj]
  exact Commute.sum_right _ _ _ fun _ _ =>
    D.external_commute (show a ≠ c from fun he => ha (he.symm ▸ hc)) _ _

end Layout


end Embed

end Exciton
