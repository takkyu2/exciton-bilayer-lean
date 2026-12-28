module

public import Exciton.Stiffness

/-! A directed circuit winding once on a rectangular torus of side lengths at least three. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Winding

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {S : ι → ℕ}
    [∀ i, NeZero (S i)] {w : Edge S → ℝ} {r : ι → ℝ} {U β : ℝ} {m : ℕ}
omit [Fintype ι] [∀ i, NeZero (S i)] in
theorem separate (hS : ∀ i, 3 ≤ S i) {d e : Edge S}
    (h : tip d = tip e) (k : d.1 = e.1) : d = e := by
  rcases d with ⟨x,i⟩
  rcases e with ⟨y,j⟩
  change x = y at k
  subst y
  by_cases he : i = j
  · subst j; rfl
  have hh := congrFun h i
  rw [tip_dir,tip_ne x he] at hh
  have hz := ZMod.one_eq_zero_iff.mp (add_left_cancel (hh.trans (add_zero _).symm))
  have := hS i
  omega

omit [Fintype ι] [∀ i, NeZero (S i)] in
theorem no_reverse (hS : ∀ i, 3 ≤ S i) {d e : Edge S}
    (h : d.1 = tip e) : tip d ≠ e.1 := by
  rcases d with ⟨x,i⟩
  rcases e with ⟨y,j⟩
  change x = tip (y,j) at h
  subst x
  intro he
  have hh := congrFun he j
  change tip (tip (y,j),i) j = y j at hh
  by_cases hi : j = i
  · subst i
    rw [tip_dir,tip_dir,add_assoc] at hh
    have ht : (↑(2:ℕ) : ZMod (S j)) = 0 := by
      rw [Nat.cast_ofNat,← one_add_one_eq_two]
      exact add_left_cancel (hh.trans (add_zero _).symm)
    have hv := congrArg ZMod.val ht
    rw [ZMod.val_natCast_of_lt (show 2 < S j from hS _),ZMod.val_zero] at hv
    contradiction
  rw [tip_ne _ hi,tip_dir] at hh
  have hz := ZMod.one_eq_zero_iff.mp (add_left_cancel (hh.trans (add_zero _).symm))
  have := hS j
  omega

def row (S : ι → ℕ) (i : ι) (k : ℕ) : Point S := Pi.single i (k:ZMod (S i))

omit [Fintype ι] [∀ i, NeZero (S i)] in
theorem next_row (i : ι) (k : ℕ) : tip (row S i k,i) = row S i (k+1) := by
  funext j
  by_cases he : j = i
  · subst j; simp [row]
  rw [tip_ne _ he]
  simp [row,Pi.single_eq_of_ne he]

omit [Fintype ι] [∀ i, NeZero (S i)] in
theorem row_period (i : ι) : row S i (S i) = row S i 0 := by
  simp [row]

omit [Fintype ι] [∀ i, NeZero (S i)] in
theorem row_ne {i : ι} {k : ℕ} (hk : 0 < k) (ht : k < S i) :
    row S i k ≠ row S i 0 := by
  intro he
  have h := congrArg ZMod.val (congrFun he i)
  simp only [row,Pi.single_eq_same,ZMod.val_natCast_of_lt ht,Nat.cast_zero,ZMod.val_zero] at h
  omega

end Winding

end Exciton
