module

public import Exciton.Away
public import Exciton.BondBound

/-! General contact graphs with one label per pair, independent of microscopic multiplicities. -/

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

structure Links (T ι : Type) [DecidableEq T] where
  l : ι → T
  r : ι → T
  proper : ∀ i, l i ≠ r i
  simple : Function.Injective (fun i => ({l i,r i} : Finset T))

namespace Links
variable (G : Links T ι)

def ends (i : ι) : Finset T := {G.l i,G.r i}

def starAt (a : T) : Finset ι := univ.filter fun i => a ∈ G.ends i

def near (i : ι) : Finset ι := G.starAt (G.l i) ∪ G.starAt (G.r i)

def Degree (d : ℕ) := ∀ a, (G.starAt a).card ≤ d

omit [Fintype T] [DecidableEq ι] in
theorem in_star {a : T} {i : ι} : i ∈ G.starAt a ↔ a ∈ G.ends i := by simp [starAt]

omit [Fintype T] in
theorem away {i j : ι} :
    i ∉ G.near j ↔ ∀ a ∈ G.ends j, a ∉ G.ends i := by
  simp only [near,mem_union,in_star,not_or,ends,forall_mem_insert,mem_singleton,forall_eq]

omit [Fintype T] in
theorem cover : Cover G.near := by
  constructor
  · intro i; simp [near,in_star,ends]
  intro i j hij
  by_contra h
  apply (not_not.mpr hij)
  rw [G.away]
  intro a ha hb
  exact (G.away.mp h a hb) ha

omit [Fintype T] in
theorem size (hd : G.Degree d) (i : ι) : (G.near i).card ≤ 2*d := by
  rw [two_mul]
  exact (card_union_le ..).trans (Nat.add_le_add (hd _) (hd _))

omit [Fintype T] [Fintype ι] [DecidableEq ι] in
theorem unique (i j : ι) : ∃ a ∈ G.ends i, i ≠ j → a ∉ G.ends j := by
  by_cases he : i = j
  · exact ⟨G.l i,by simp [ends],fun h => (h he).elim⟩
  by_contra! hh
  apply he
  apply G.simple
  have hs : G.ends i ⊆ G.ends j := fun a ha => (hh a ha).2
  exact eq_of_subset_of_card_le hs (by simp [G.proper])

end Links


end Embed

end Exciton
