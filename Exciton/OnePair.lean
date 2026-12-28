module

public import Exciton.CellGap

/-! A two-site molecule with all other sites singly available, placed in any finite set. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Tile

open Torus Magnet Cold Embed
open scoped ComplexOrder ComplexConjugate
variable {X : Type} [DecidableEq X] {x y z : X} {U t : ℝ}

def isolated (hu : 0 < U) (x : X) : Island X U where
  X := Unit
  E := Empty
  p _ := x
  injective _ _ _ := Subsingleton.elim _ _
  f := ⟨Empty.elim,Empty.elim,Empty.elim⟩
  left := univ
  positive := by
    refine ⟨fun i => Empty.elim i, fun i => Empty.elim i, ?_,hu⟩
    intro i j
    have he : i = j := Subsingleton.elim _ _
    subst j
    exact ⟨0,.stay ..⟩
  two := fun i => Empty.elim i
  major := by decide

def pairNet (t : ℝ) : Net Bool Unit :=
  ⟨fun _ => true, fun _ => false,fun _ => t⟩

theorem pair_linked (t : ℝ) : Linked (pairNet t) := by
  intro i j
  cases i <;> cases j
  · exact ⟨0,.stay ..⟩
  · exact ⟨1,.step ⟨(),.inl ⟨rfl,rfl⟩⟩ (.stay 0 _)⟩
  · exact ⟨1,.step ⟨(),.inr ⟨rfl,rfl⟩⟩ (.stay 0 _)⟩
  · exact ⟨0,.stay ..⟩

def twin (hu : 0 < U) (ht : 0 < t) (hne : x ≠ y) : Island X U where
  X := Bool
  E := Unit
  p i := if i then y else x
  injective := by
    intro i j
    cases i <;> cases j <;> simp [hne,Ne.symm hne]
  f := pairNet t
  left := {false}
  positive := ⟨fun _ => (show true ≠ false by decide),fun _ => ht,pair_linked t,hu⟩
  two := by intro i; simp [pairNet,color]
  major := by decide

abbrev Rest (x y : X) := {z : X // z ≠ x ∧ z ≠ y}

def group (x y : X) (z : X) : Option (Rest x y) :=
  if h : z ≠ x ∧ z ≠ y then some ⟨z,h⟩ else none

def blockAt (hu : 0 < U) (ht : 0 < t) (hne : x ≠ y) :
    Option (Rest x y) → Island X U
  | none => twin hu ht hne
  | some z => isolated hu z.val

def sparsePlan (hu : 0 < U) (ht : 0 < t) (hne : x ≠ y) :
    Layout (Option (Rest x y)) X U where
  piece := blockAt hu ht hne
  label := group x y
  range := by
    intro a z
    cases a with
    | none =>
      change (∃ i : Bool, (if i then y else x) = z) ↔ group x y z = none
      simp [group]
      grind
    | some w =>
      change (∃ _ : Unit, w.val = z) ↔ group x y z = some w
      simp only [exists_const,group]
      split
      · rw [Option.some.injEq,Subtype.ext_iff]
        exact eq_comm
      next hn =>
        simp
        exact fun he => hn (he ▸ w.property)

theorem one (hu : 0 < U) (ht : 0 < t) (hne : x ≠ y) [Fintype X] :
    (sparsePlan hu ht hne).first = 1 := by
  rw [Layout.first,Fintype.sum_option]
  have he (z : Rest x y) : ((sparsePlan hu ht hne).piece (some z)).leftᶜ.card = 0 := by
    change ((univ : Finset Unit)ᶜ).card = 0
    simp
  simp only [he,sum_const_zero,add_zero]
  change (({false} : Finset Bool)ᶜ).card = 1
  decide

theorem grouped {w : X} (h : w ≠ z) :
    group x y w = group x y z ↔ (w = x ∧ z = y) ∨ (w = y ∧ z = x) := by
  unfold group
  split <;> split <;> simp [Subtype.ext_iff] <;> grind


end Tile

end Exciton
