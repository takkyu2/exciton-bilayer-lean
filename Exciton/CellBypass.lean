module

public import Exciton.CellSidestep

/-! Every elementary step has a replacement of length at most six away from the two dimer endpoints. -/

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

theorem road_through (hab : b ≠ a) (hp : 4 ≤ P a)
    (hx : within P N x b ≠ 0) (hy : within P N (tip (tip (x,b),b)) b ≠ 0) :
    Walk (road P N (freeSite a)) 6 x (tip (tip (x,b),b)) := by
  let R := road P N (freeSite a)
  have hh (x : Box P N) (hx : within P N x b ≠ 0)
      (hy : within P N (tip (tip (x,b),b)) b ≠ 0) (hv : freeSite a (within P N (tip (x,b)))) :
      Walk R 2 x (tip (tip (x,b),b)) :=
    (road_one (off_row hab hx) hv).join (road_one hv (off_row hab hy))
  by_cases h : freeSite a (within P N (tip (x,b)))
  · exact (hh x hx hy h).mono (by decide)
  have hv := off_column hp h
  have he (x : Box P N) :
      tip (tip (tip (x,a),a),b) = tip (tip (tip (x,b),a),a) := by
    rw [commute_tip _ a b,commute_tip x a b]
  have hb (x : Box P N) : within P N (tip (tip (x,a),a)) b = within P N x b := by
    rw [internal_value,internal_value,tip_ne _ hab,tip_ne _ hab]
  have hf : tip (tip (tip (tip (x,a),a),b),b) = tip (tip (tip (tip (x,b),b),a),a) := by
    rw [he,he]
  have H := hh (tip (tip (x,a),a)) (by rwa [hb]) (by rwa [hf,hb])
    (by rw [he,internal_value,internal_value]; exact hv)
  rw [hf] at H
  exact ((sideways hab hx).join H).join (sideways hab hy).rev

theorem road_step (hab : b ≠ a) (hp : ∀ i, 4 ≤ P i) (x : Box P N) (i : ι) :
    Walk (road P N (freeSite a)) 6 (detour P N b x) (detour P N b (tip (x,i))) := by
  unfold detour
  by_cases hx : within P N x b = 0
  · rw [ite_eq_left hx]
    have hz := row_start (hp b) hx
    by_cases hi : b = i
    · subst i
      rw [ite_eq_right hz]
      exact .stay ..
    have ht : within P N (tip (x,i)) b = 0 := by rwa [internal_value,tip_ne _ hi]
    rw [ite_eq_left ht,commute_tip x i b]
    exact (road_one (off_row hab hz) (i:=i) (off_row hab (by
      rwa [internal_value,tip_ne _ hi]))).mono (by decide)
  rw [ite_eq_right hx]
  split
  · next hy =>
    have hi : b = i := by
      by_contra hn
      rw [internal_value,tip_ne _ hn] at hy
      exact hx hy
    subst i
    exact road_through hab (hp a) hx (row_start (hp b) hy)
  next hy => exact (road_one (off_row hab hx) (off_row hab hy)).mono (by decide)

end Tile

end Exciton
