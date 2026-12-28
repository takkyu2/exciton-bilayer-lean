module

public import Exciton.VortSlice

/-! A unit-slope cutoff with a flat interior and an annular discrete derivative. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Classical in
def flap (o z : Point N) (i j : ι) (r : ℕ) (x : Point N) : ℝ :=
  if sliceAt z i j x then (↑(4*r - max (3*r) (distance o x) : ℕ) : ℝ) else 0

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
open Classical in
theorem flap_near (h : distance o x ≤ 3*r) :
    flap o z i j r x = if sliceAt z i j x then (r:ℝ) else 0 := by
  simp only [flap,show 4*r - max (3*r) (distance o x) = r by omega]

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem flap_far (h : 4*r ≤ distance o x) : flap o z i j r x = 0 := by
  simp [flap,show 4*r - max (3*r) (distance o x) = 0 by omega]

def ringSet (o z : Point N) (i j : ι) (r : ℕ) :=
  (disc o z i j (5*r)).filter fun x => 2*r < distance o x

theorem ring_iff : x ∈ ringSet o z i j r ↔
    (distance o x ≤ 5*r ∧ sliceAt z i j x) ∧ 2*r < distance o x := by
  simp only [ringSet,mem_filter,disc_iff]

theorem ring_count (o z : Point N) (i j : ι) (hr : 0 < r) :
    (ringSet o z i j r).card ≤ 121*r^2 := by
  refine (card_le_card (filter_subset _ _)).trans ((disc_card _ _ _ _ (5*r)).trans ?_)
  have he : 2*(5*r)+1 ≤ 11*r := by omega
  simpa only [mul_pow,show 11^2 = (121:ℕ) by decide] using Nat.pow_le_pow_left he 2

theorem flap_bd (o z : Point N) (i j a : ι) (hr : 0 < r)
    (ha : a = i ∨ a = j) (x : Point N) :
    |bd (flap o z i j r) a x| ≤ 1 ∧
    (x ∉ ringSet o z i j r → bd (flap o z i j r) a x = 0) := by
  classical
  have ht := back o x a
  simp only [bd,flap,slice_move z x i j a ha,ring_iff]
  by_cases hx : sliceAt z i j x
  · simp only [hx,ite_true,and_true]
    constructor
    · rw [abs_le]
      constructor
      · rw [le_sub_iff_add_le,neg_add_eq_sub,sub_le_iff_le_add]
        exact_mod_cast (show 4*r-max (3*r) (distance o x) ≤
          (4*r-max (3*r) (distance o (x - Torus.unit N a)))+1 by omega)
      rw [sub_le_iff_le_add]
      exact_mod_cast (show 4*r-max (3*r) (distance o (x - Torus.unit N a)) ≤
        1+(4*r-max (3*r) (distance o x)) by omega)
    intro he
    rw [sub_eq_zero,Nat.cast_inj]
    omega
  simp [hx]

end Exciton.Boreas.Vortex
