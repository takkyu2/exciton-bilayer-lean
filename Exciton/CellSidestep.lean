module

public import Exciton.CellRoad

/-! Divert a path around the strong edge of a sparse cell. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Tile

open Torus Spread
variable {ι : Type} [DecidableEq ι] {P N : ι → ℕ} [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
    {a b i : ι} {x y : Box P N} {z : Point P}

def freeSite (a : ι) (z : Point P) := z ≠ 0 ∧ z ≠ tip (0,a)

def detour (P N : ι → ℕ) [∀ i, NeZero (P i)] [∀ i, NeZero (N i)] (b : ι)
    (x : Box P N) : Box P N := if within P N x b = 0 then tip (x,b) else x

omit [∀ i, NeZero (P i)] in
theorem off_row (hab : b ≠ a) (h : z b ≠ 0) : freeSite a z := by
  refine ⟨fun he => h (by rw [he]; rfl),fun he => h ?_⟩
  rw [he,tip_ne _ hab]; rfl

theorem off_column (hp : 4 ≤ P a) (h : ¬freeSite a z) :
    freeSite a (tip (tip (z,a),a)) := by
  have h₀ : z = 0 ∨ z = tip (0,a) := not_and_or.mp (show ¬(z ≠ 0 ∧ z ≠ tip (0,a)) from h) |>.imp not_not.mp not_not.mp
  have h₁ : (z a).val ≤ 1 := by
    rcases h₀ with rfl|rfl
    · simp
    rw [tip_dir,Plane.plus_one_val,Pi.zero_apply,ZMod.val_zero]
    split <;> omega
  have h₂ : (tip (tip (z,a),a) a).val = (z a).val + 2 := by
    rw [tip_dir,tip_dir,Plane.plus_one_val,Plane.plus_one_val]
    split_ifs <;> omega
  refine ⟨fun he => ?_,fun he => ?_⟩
  · rw [he,Pi.zero_apply,ZMod.val_zero] at h₂
    omega
  rw [he,tip_dir,Plane.plus_one_val,Pi.zero_apply,ZMod.val_zero] at h₂
  split at h₂ <;> omega

theorem road_one (hx : freeSite a (within P N x))
    (hy : freeSite a (within P N (tip (x,i)))) :
    Walk (road P N (freeSite a)) 1 x (tip (x,i)) :=
  .step ⟨⟨(x,i),hx,hy⟩,.inl ⟨rfl,rfl⟩⟩ (.stay 0 _)

theorem sideways (hab : b ≠ a) (hx : within P N x b ≠ 0) :
    Walk (road P N (freeSite a)) 2 x (tip (tip (x,a),a)) := by
  have h₁ : within P N (tip (x,a)) b ≠ 0 := by rwa [internal_value,tip_ne _ hab]
  have h₂ : within P N (tip (tip (x,a),a)) b ≠ 0 := by rwa [internal_value,tip_ne _ hab]
  exact (road_one (off_row hab hx) (off_row hab h₁)).join
    (road_one (off_row hab h₁) (off_row hab h₂))

theorem row_start (hp : 4 ≤ P b) (hx : within P N x b = 0) :
    within P N (tip (x,b)) b ≠ 0 := by
  rw [internal_value,tip_dir,hx,zero_add]
  exact fun h => by have := ZMod.one_eq_zero_iff.mp h; omega

omit [∀ i, NeZero (P i)] in
theorem commute_tip (x : Point P) (a b : ι) : tip (tip (x,a),b) = tip (tip (x,b),a) :=
  add_right_comm _ _ _

end Tile

end Exciton
