module

public import Exciton.VortPlane

/-! A cyclic cut outside the supporting box, with a one-step buffer. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


variable {M : Type} [AddCommGroup M] {f g : Point N → M}
    {a : ι} {c : ZMod (N i)} {q : Faces N} {u : Lines N}


def notch (o : Point N) (r : ℕ) (i : ι) := o i + (↑(r+2) : ZMod (N i))

def boxed (o : Point N) (r : ℕ) (f : Point N → M) :=
  ∀ x : Point N, ∀ i, r < Plane.rad (x i-o i) → f x = 0

def fits (N : ι → ℕ) (r : ℕ) := ∀ i, 2*r+4 < N i

omit [Fintype ι] [∀ i, NeZero (N i)] [DecidableEq ι] in
theorem fits.mono (h : fits N r) (hs : s ≤ r) : fits N s :=
  fun k => by have := h k; omega

omit [Fintype ι] [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem notch_far (h : fits N r) (o : Point N) (i : ι) :
    r < Plane.rad (notch o r i-o i) := by
  have hl := h i
  rw [notch,add_sub_cancel_left,Plane.rad,ZMod.val_natCast_of_lt (by omega : r+2 < N i)]
  omega

omit [Fintype ι] [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem notch_near (h : x i+1 = notch o r i) :
    Plane.rad (x i-o i) ≤ r+1 := by
  have he : x i = o i + (↑(r+1) : ZMod (N i)) := by
    apply add_right_cancel (b:=1)
    rw [h,notch,show r+2=r+1+1 by omega,Nat.cast_add,Nat.cast_one,add_assoc]
  rw [he,add_sub_cancel_left]
  exact rad_cast _

omit [Fintype ι] [DecidableEq ι] in
theorem outside_arc (h : r+1 < Plane.rad (x i-o i)) {k : ℕ}
    (hk : k < (x i-notch o r i).val) :
    r < Plane.rad (notch o r i + (k : ZMod (N i)) - o i) := by
  rw [Plane.rad] at h
  let v := (x i-o i).val
  have hv : r+2 ≤ v ∧ v+r+2 ≤ N i := by unfold v; omega
  have he : x i - notch o r i = (↑(v-(r+2)) : ZMod (N i)) := by
    rw [Nat.cast_sub hv.1,notch,← sub_sub]
    simp [v]
  rw [he,ZMod.val_natCast_of_lt (by omega : v-(r+2) < N i)] at hk
  rw [notch,add_assoc,add_sub_cancel_left,← Nat.cast_add,Plane.rad,
      ZMod.val_natCast_of_lt (by omega : r+2+k < N i)]
  omega

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem boxed.cut (h : boxed o r f) (hf : fits N r) (i : ι) (x : Point N) :
    f (put x i (notch o r i)) = 0 := by
  apply h _ i
  rw [put_same]
  exact notch_far hf o i

theorem onSites.boxed (h : onSites q (ball o r)) : boxed o r q := by
  intro x i hi
  exact h x fun hx => hi.not_ge (mem_filter.mp (axis_band (mem_ball.mp hx) i)).2

omit [Fintype ι] in
theorem boxed.arc (h : boxed o r f) (i : ι) :
    boxed o (r+1) (arcSum i (notch o r i) f) := by
  intro x j hj
  by_cases he : j = i
  · subst j
    apply sum_eq_zero
    intro k hk
    apply h _ i
    rw [put_same]
    exact outside_arc hj (mem_range.mp hk)
  apply arc_apply_zero
  intro v
  apply h _ j
  rw [put_ne _ _ he]
  omega

end Exciton.Boreas.Vortex
