module

public import Exciton.VortZone

/-! Coordinate sums and prefixes on a cyclic line, with a specified cut and arbitrary abelian target. -/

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

def put (x : Point N) (i : ι) (t : ZMod (N i)) := Function.update x i t

def diff (i : ι) (f : Point N → M) (x : Point N) := f (x+Torus.unit N i)-f x

def loopSum (i : ι) (f : Point N → M) (x : Point N) := ∑ t, f (put x i t)

def arcSum (i : ι) (c : ZMod (N i)) (f : Point N → M) (x : Point N) :=
  ∑ k ∈ range (x i-c).val, f (put x i (c+k))

section
omit [Fintype ι] [∀ i, NeZero (N i)]

@[simp] theorem put_same (x : Point N) (i : ι) (c : ZMod (N i)) : put x i c i = c :=
  Function.update_self ..

theorem put_ne (x : Point N) (c : ZMod (N i)) (h : j ≠ i) : put x i c j = x j :=
  Function.update_of_ne h ..

@[simp] theorem put_back (x : Point N) (i : ι) : put x i (x i) = x :=
  Function.update_eq_self ..

@[simp] theorem put_twice (x : Point N) (i : ι) (c d : ZMod (N i)) :
    put (put x i c) i d = put x i d := Function.update_idem ..

theorem put_step (x : Point N) (i : ι) :
    put x i (x i+1) = x + Torus.unit N i := by
  funext k
  by_cases h : k = i
  · subst k; simp [Torus.unit]
  simp [put_ne _ _ h,Torus.unit,Pi.single_eq_of_ne h]

theorem put_skip (x : Point N) (i : ι) (c : ZMod (N i)) :
    put (x+Torus.unit N i) i c = put x i c := by
  rw [← put_step,put_twice]

theorem put_move (x : Point N) (i j : ι) (c : ZMod (N i)) (h : j ≠ i) :
    put (x+Torus.unit N j) i c = put x i c + Torus.unit N j := by
  funext k
  by_cases hk : k = i
  · subst k; simp [Torus.unit,Pi.single_eq_of_ne h.symm]
  rw [put_ne _ _ hk,Pi.add_apply,Pi.add_apply,put_ne _ _ hk]

theorem put_swap (x : Point N) (c : ZMod (N i)) (d : ZMod (N j)) (h : i ≠ j) :
    put (put x i c) j d = put (put x j d) i c := by
  funext k
  by_cases hk : k = i
  · subst k; rw [put_ne _ _ h,put_same,put_same]
  by_cases hh : k = j
  · subst k; rw [put_ne _ _ h.symm,put_same,put_same]
  rw [put_ne _ _ hh,put_ne _ _ hk,put_ne _ _ hk,put_ne _ _ hh]

theorem diff_comm (i j : ι) (f : Point N → M) : diff i (diff j f) = diff j (diff i f) := by
  funext x
  simp only [diff,add_right_comm x (Torus.unit N i) (Torus.unit N j)]
  abel

theorem diff_sub (i : ι) (f g : Point N → M) : diff i (f-g) = diff i f - diff i g := by
  funext x; simp only [diff,Pi.sub_apply]; abel

theorem diff_prefix (h : j ≠ i) (c : ZMod (N i)) (f : Point N → M) :
    diff j (arcSum i c f) = arcSum i c (diff j f) := by
  funext x
  have he : (x+Torus.unit N j) i = x i := tip_ne x h.symm
  simp only [diff,arcSum,he,put_move x i j _ h,sum_sub_distrib]

end

omit [Fintype ι] in
theorem diff_loop (h : j ≠ i) (f : Point N → M) :
    diff j (loopSum i f) = loopSum i (diff j f) := by
  funext x
  simp only [loopSum,diff,put_move x i j _ h,sum_sub_distrib]

omit [Fintype ι] in
theorem loop_const (i : ι) (c : ZMod (N i)) (f : Point N → M) (x : Point N) :
    loopSum i f (put x i c) = loopSum i f x := by simp [loopSum]

end Exciton.Boreas.Vortex
