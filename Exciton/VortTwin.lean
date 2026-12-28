module

public import Exciton.VortRamp

/-! Two distinct axes exhaust the planar lattice, so only one component of the curl is needed. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

variable {a k : ι} {q : Faces N} {b b' : ι → Point N → ℝ} {w : ℕ}


structure Twin (i j : ι) : Prop where
  ne : i ≠ j
  covers : ∀ k, k = i ∨ k = j

omit [DecidableEq ι] in
theorem twins (hd : Fintype.card ι = 2) : ∃ i j : ι, Twin i j := by
  classical
  obtain ⟨i,j,h⟩ := axes hd.ge
  have he : ({i,j} : Finset ι) = univ := eq_of_subset_of_card_le (subset_univ _)
    (by simp [h,hd])
  refine ⟨i,j,h,fun k => ?_⟩
  have hh : k ∈ ({i,j} : Finset ι) := by rw [he]; exact mem_univ _
  simpa using hh

omit [Fintype ι] [DecidableEq ι] [∀ k, NeZero (N k)] in
theorem Twin.slice (h : Twin i j) (x y : Point N) : sliceAt x i j y :=
  fun k hi hj => ((h.covers k).elim hi hj).elim

theorem Twin.volume (h : Twin i j) (x : Point N) (r : ℕ) :
    (ball x r).card ≤ (2*r+1)^2 := by
  have he : ball x r ⊆ disc x x i j r :=
    fun y hy => disc_iff.mpr ⟨mem_ball.mp hy,h.slice x y⟩
  exact (card_le_card he).trans (disc_card ..)

theorem Twin.total (h : Twin i j) (hn : neutral q) :
    (∑ y, (q y i j : ℝ)) = 0 := by
  have he := hn 0 i j
  simp only [flux,h.slice,ite_true] at he
  exact_mod_cast he

theorem Twin.realizes (h : Twin i j) (hc : Cycle q)
    (he : ∀ x, rcurl b x i j = (q x i j : ℝ)) : realizes b q univ := by
  intro x _ k a
  have hg (t : ι) : q x t t = 0 := congrFun (hc.diag t) x
  rcases h.covers k with rfl|rfl <;> rcases h.covers a with rfl|rfl
  · simp [rcurl,hg]
  · exact he x
  · have ht := he x
    unfold rcurl at ht ⊢
    rw [← neg_sub,ht]
    exact (Int.cast_neg _).symm.trans (congrArg Int.cast (congrFun (hc.skew _ _) x).symm)
  simp [rcurl,hg]

def profile (i j : ι) (y : Point N) (r : ℕ) (x : Point N) :=
  strip y r i x * strip y r j x

omit [DecidableEq ι] in
theorem Twin.point (h : Twin i j) (x y : Point N) :
    profile i j y 0 x = if x=y then 1 else 0 := by
  have he : x = y ↔ x i = y i ∧ x j = y j :=
    ⟨fun e => by rw [e]; simp,fun e => funext fun k => by
      rcases h.covers k with rfl|rfl; exact e.1; exact e.2⟩
  simp only [profile,strip,band_single,mem_singleton,sub_eq_zero,card_singleton,Nat.cast_one,
    inv_one,he]
  split_ifs <;> simp_all

end Exciton.Boreas.Vortex
