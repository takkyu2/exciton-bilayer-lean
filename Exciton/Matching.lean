module

public import Exciton.Orbitals

/-! A family of directed dimers with an injective successor. All other sites are singles. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Orbital

variable {X : Type} [DecidableEq X]

structure Matching (X : Type) where
  start : Finset X
  next : X ≃ X
  separate : ∀ x ∈ start, next x ∉ start
  dilute : Bool

namespace Matching

def opposite (a : Matching X) (x : X) := if x ∈ a.start then a.next x
  else if a.next.symm x ∈ a.start then a.next.symm x else x

def top (a : Matching X) (x : X) := if x ∈ a.start then false
  else if a.next.symm x ∈ a.start then true else a.dilute

variable {a : Matching X} {x : X}

theorem first (hx : x ∈ a.start) :
    a.opposite x = a.next x ∧ a.top x = false ∧ a.next x ≠ x := by
  exact ⟨ite_eq_left hx,ite_eq_left hx,fun h => a.separate x hx (h.symm ▸ hx)⟩

theorem second (hx : x ∈ a.start) :
    a.opposite (a.next x) = x ∧ a.top (a.next x) = true := by
  simp [opposite,top,hx,a.separate x hx]

theorem classify (a : Matching X) (x : X) :
    x ∈ a.start ∨ (∃ y ∈ a.start, x = a.next y) ∨
      (a.opposite x = x ∧ a.top x = a.dilute) := by
  by_cases h : x ∈ a.start
  · exact Or.inl h
  by_cases k : a.next.symm x ∈ a.start
  · exact Or.inr (Or.inl ⟨_,k,(a.next.apply_symm_apply x).symm⟩)
  exact Or.inr (Or.inr (by simp [opposite,top,h,k]))

def pairs (a : Matching X) : Pairing X where
  mate := a.opposite
  high := a.top
  dilute := a.dilute
  inv x := by
    rcases a.classify x with h|⟨y,h,rfl⟩|⟨h,_⟩
    · rw [(first h).1,(second h).1]
    · rw [(second h).1,(first h).1]
    rw [h,h]
  fixed x h := by
    rcases a.classify x with k|⟨y,k,rfl⟩|⟨_,hk⟩
    · exact ((first k).2.2 ((first k).1.symm.trans h)).elim
    · exact ((first k).2.2 (h.symm.trans (second k).1)).elim
    exact hk
  other x h := by
    rcases a.classify x with k|⟨y,k,rfl⟩|⟨hk,_⟩
    · rw [(first k).1,(first k).2.1,(second k).2]; rfl
    · rw [(second k).1,(second k).2,(first k).2.1]; rfl
    contradiction

variable [Fintype X]

theorem count_formula (a : Matching X) :
    (univ.filter fun x => a.pairs.high x = false).card =
      if a.dilute then a.start.card else Fintype.card X - a.start.card := by
  by_cases h : a.dilute = true
  · have he : (univ.filter fun x => a.pairs.high x = false) = a.start := by
      ext x
      by_cases hx : x ∈ a.start <;> simp [pairs,top,h,hx]
    rw [he,ite_eq_left h]
  have he : (univ.filter fun x => a.pairs.high x = false) = univ \ a.start.image a.next := by
    ext x
    have hh : x ∈ a.start.image a.next ↔ a.next.symm x ∈ a.start := by
      simp [mem_image,← a.next.eq_symm_apply]
    by_cases hx : x ∈ a.start
    · have hn : a.next.symm x ∉ a.start := fun ht => a.separate _ ht (by simpa using hx)
      simp [pairs,top,hx,hh,hn]
    by_cases hn : a.next.symm x ∈ a.start <;> simp [pairs,top,h,hx,hh,hn]
  rw [he,ite_eq_right h,card_sdiff_of_subset (subset_univ _),card_univ,
    card_image_of_injective _ a.next.injective]

end Matching
end Orbital
end Exciton
