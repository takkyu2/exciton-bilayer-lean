module

public import Exciton.VortPacket

/-! One-sided elimination leaves a fresh, separated witness at the contact point. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


variable {B : ℕ} {D R : ℝ} {P Q S : Packet N}

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem apart.sub (h : apart X Y r) {X' Y' : Finset (Point N)} (hx : X' ⊆ X)
    (hy : Y' ⊆ Y) : apart X' Y' r :=
  fun x hx' y hy' => h x (hx hx') y (hy hy')

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem apart.left (h : apart X Y r) (h' : apart Z Y r) : apart (X ∪ Z) Y r := by
  intro x hx y hy
  rcases mem_union.mp hx with hx|hx
  · exact h x hx y hy
  exact h' x hx y hy

theorem sparse.glue (h : sparse X r) (h' : sparse Y r)
    (hh : apart X Y (3*(r-1))) : sparse (X ∪ Y) r := by
  intro x hx y hy hne
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact h _ hx _ hy hne
  · exact hh _ hx _ hy
  · exact hh.symm _ hx _ hy
  exact h' _ hx _ hy hne

theorem log_four : Real.log 4 ≤ 2 := by
  rw [show (4:ℝ) = 2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem Good.keep (h : Good B n D R P) (hy : y ∈ Q.sites)
    (hd : apart P.all Q.all (3*(scale n-1))) (hx : x ∈ P.sites)
    (he : distance x y ≤ 256*scale n) :
    Good B n D R (P.keep y) := by
  have h₁ : apart P.gone {y} (3*(scale n-1)) :=
    hd.sub subset_union_right (singleton_subset_iff.mpr (mem_union_left _ hy))
  have hn : y ∉ P.gone := fun h => disjoint_left.mp h₁.disjoint h (mem_singleton_self _)
  refine ⟨h.history,?_,?_,h.cover,h.marks,h.size,h.exact_mass,?_⟩
  · have ht : Vortex.sparse ({y} : Finset _) (scale n) := by simp [Vortex.sparse]
    simpa only [Packet.keep,singleton_union] using ht.glue h.sparse h₁.symm
  · intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact ⟨x,hx,he⟩
    exact h.close z hz
  have ha := h.price
  unfold Packet.paid at *
  simp only [Packet.keep,card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one] at ha ⊢
  linarith only [ha,log_four]

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem Packet.keep_sub (P : Packet N) (hy : y ∈ Q.sites) :
    (P.keep y).all ⊆ P.all ∪ Q.all := by
  simp only [Packet.all,Packet.keep]
  intro z hz
  simp only [mem_union,mem_insert] at hz ⊢
  grind

end Exciton.Boreas.Vortex
