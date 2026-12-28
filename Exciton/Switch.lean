module

public import Exciton.HopLie

/-! Site transpositions and simultaneous vacancy / occupancy tests in a fixed sector. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Spread

open Weak
variable {X : Type} [DecidableEq X] [Fintype X] {m : ℕ} {x y z v : X}

theorem left_on (m : ℕ) (x y : X) : O m x x * O m x y = O m x y := by
  ext s t
  rw [multiply_fixed]
  have h : bit x false * bit x true = 1 - bit x true * bit x false :=
    eq_sub_of_add_eq (bit_unit x false)
  change (singleHop x x * singleHop x y) s.1 t.1 = singleHop x y s.1 t.1
  rw [singleHop,singleHop,← Matrix.mul_assoc,Matrix.mul_assoc _ (bit x false),
    h,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,bit_square,Matrix.zero_mul,sub_zero]

theorem left_off (m : ℕ) (he : x ≠ y) : O m y y * O m x y = 0 := by
  ext s t
  rw [O_diag,diagonal_mul,Matrix.zero_apply]
  split
  · next hv =>
    rw [one_mul]
    by_contra hn
    exact (singleHop_support hn).2.1 (mem_erase.mpr ⟨he.symm,hv⟩)
  rw [zero_mul]

theorem right_on (m : ℕ) (x y : X) : O m x y * O m y y = O m x y := by
  simpa only [conjTranspose_mul,O_adj] using congrArg Matrix.conjTranspose (left_on m y x)

theorem right_off (m : ℕ) (he : x ≠ y) : O m x y * O m x x = 0 := by
  simpa only [conjTranspose_mul,O_adj,conjTranspose_zero] using
    congrArg Matrix.conjTranspose (left_off m (Ne.symm he))

theorem twice_off (m : ℕ) (he : x ≠ y) : O m x y * O m x y = 0 := by
  exact (congrArg (O m x y * ·) (left_on m x y).symm).trans
    (by rw [← Matrix.mul_assoc,right_off m he,zero_mul])

theorem reverse_off (m : ℕ) (he : x ≠ y) : O m x y * O m y x = O m x x - O m x x*O m y y := by
  have h : O m x y * O m y x - O m y x * O m x y = O m x x - O m y y :=
    show bracket (O m x y) (O m y x) = _ from by simp [lie]
  apply_fun (O m x x * ·) at h
  rwa [Matrix.mul_sub,Matrix.mul_sub,← Matrix.mul_assoc,left_on,← Matrix.mul_assoc,
    left_off m (Ne.symm he),zero_mul,sub_zero,number_sq] at h

def switch (m : ℕ) (x y : X) :=
  1 - O m x x - O m y y + O m x y + O m y x

theorem switch_adj (m : ℕ) (x y : X) : (switch m x y).IsHermitian := by
  simp only [IsHermitian,switch,conjTranspose_sub,conjTranspose_add,conjTranspose_one,O_adj]
  abel

theorem switch_symm (m : ℕ) (x y : X) : switch m x y = switch m y x := by
  unfold switch; abel

theorem switch_sq (m : ℕ) (x y : X) : switch m x y * switch m x y = 1 := by
  by_cases he : x = y
  · subst y
    rw [show switch m x x = 1 by unfold switch; abel,one_mul]
  simp only [switch,Matrix.mul_add,Matrix.mul_sub,Matrix.sub_mul,Matrix.add_mul,
    one_mul,mul_one,number_sq,left_on,left_off m he,left_off m (Ne.symm he),right_on,
    right_off m he,right_off m (Ne.symm he),twice_off m he,twice_off m (Ne.symm he),
    reverse_off m he,reverse_off m (Ne.symm he)]
  abel

theorem switch_on (m : ℕ) (x y : X) : switch m x y * O m x x = O m y y * switch m x y := by
  by_cases he : x = y
  · subst y
    rw [show switch m x x = 1 by unfold switch; abel,one_mul,mul_one]
  simp only [switch,Matrix.mul_add,Matrix.mul_sub,Matrix.sub_mul,Matrix.add_mul,
    one_mul,mul_one,number_sq,left_on,left_off m he,right_on,right_off m he]
  abel

theorem switch_number (m : ℕ) (x y z : X) :
    switch m x y * O m z z =
      O m (Equiv.swap x y z) (Equiv.swap x y z) * switch m x y := by
  by_cases hx : z = x
  · subst z; rw [Equiv.swap_apply_left,switch_on]
  by_cases hy : z = y
  · subst z; rw [Equiv.swap_apply_right,switch_symm,switch_on]
  rw [Equiv.swap_apply_of_ne_of_ne hx hy]
  simp only [switch,Matrix.mul_add,Matrix.mul_sub,Matrix.sub_mul,Matrix.add_mul,one_mul,mul_one,
    numbers m z x,numbers m z y,commute_ne m hx hy,commute_ne m hy hx]

def vacant (m : ℕ) (x y : X) := (1 - O m x x)*O m y y

theorem vacant_adj (m : ℕ) (x y : X) : (vacant m x y).IsHermitian := by
  simp only [IsHermitian,vacant,conjTranspose_mul,conjTranspose_sub,
    O_adj,Matrix.sub_mul,one_mul,numbers m y x]

theorem vacant_sq (m : ℕ) (x y : X) : vacant m x y * vacant m x y = vacant m x y := by
  have he : O m y y * (1 - O m x x) = (1 - O m x x) * O m y y := by
    rw [Matrix.mul_sub,Matrix.sub_mul,mul_one,one_mul,numbers]
  rw [vacant,← Matrix.mul_assoc,Matrix.mul_assoc _ (O m y y),he,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ (O m y y),number_sq]
  congr 1
  rw [Matrix.sub_mul,one_mul,Matrix.mul_sub,mul_one,number_sq,sub_self,sub_zero]

theorem switch_vacant (m : ℕ) (x y z v : X) :
    switch m x y * vacant m z v =
      vacant m (Equiv.swap x y z) (Equiv.swap x y v) * switch m x y := by
  simp only [vacant,← Matrix.mul_assoc,Matrix.mul_sub,Matrix.sub_mul,one_mul,
    switch_number m x y z]
  rw [Matrix.mul_assoc,switch_number m x y v,← Matrix.mul_assoc]


end Spread

end Exciton
