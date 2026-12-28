module

public import Exciton.VortLength

/-! Local realizations restrict to either child of a signed merge. All energy estimates survive reversal. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


variable {b : ι → Point N → ℝ} {q : Faces N}

variable {p : Faces N}

omit [DecidableEq ι] [Fintype ι] [∀ i, NeZero (N i)] in
theorem onSites.neg (h : onSites q X) : onSites (-q) X :=
  fun x hx => by rw [Pi.neg_apply,h _ hx,neg_zero]

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem onSites.add (h : onSites q X) (h' : onSites p Y) :
    onSites (q+p) (X ∪ Y) := by
  intro x hx
  rw [mem_union,not_or] at hx
  rw [Pi.add_apply,h x hx.1,h' x hx.2,add_zero]

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem realizes.neg (h : realizes b q X) : realizes (-b) (-q) X := by
  intro x hx i j
  simp only [Pi.neg_apply,Int.cast_neg,← h x hx i j,rcurl,fd]
  ring

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem cost_neg (b : ι → Point N → ℝ) (X) : cost (-b) X = cost b X := by
  simp only [cost,strength,Pi.neg_apply,even_two.neg_pow]

theorem realizes.split (h : realizes b (q+p) (collar (X ∪ Y) r))
    (hs : onSites q X) (ht : onSites p Y) (hd : Disjoint (collar X r) (collar Y r)) :
    realizes b q (collar X r) ∧ realizes b p (collar Y r) := by
  rw [collar_union] at h
  constructor
  · intro x hx i j
    have hn : x ∉ Y := fun hy => disjoint_left.mp hd hx (collar_sub Y r hy)
    rw [h x (mem_union_left _ hx) i j,Pi.add_apply,ht x hn,add_zero]
  intro x hx i j
  have hn : x ∉ X := fun hy => disjoint_left.mp hd (collar_sub X r hy) hx
  rw [h x (mem_union_right _ hx) i j,Pi.add_apply,hs x hn,zero_add]

end Exciton.Boreas.Vortex
