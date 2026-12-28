module

public import Exciton.VortArc

/-! Coordinate line calculus for reconstructing compact representatives. -/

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

section
omit [Fintype ι] [∀ i, NeZero (N i)]

theorem arc_apply_zero (h : ∀ v : ZMod (N i), f (put x i v) = 0) :
    arcSum i c f x = 0 := sum_eq_zero (fun _ _ => h _)

theorem diff_seam (h : j ≠ i) (c : ZMod (N i)) (f : Point N → M) :
    diff j (seamAt i c f) = seamAt i c (diff j f) := by
  funext x
  have he : (x+Torus.unit N j) i = x i := tip_ne x h.symm
  simp only [diff,seamAt,he]
  split <;> simp

theorem diff_zero (i : ι) : diff i (0 : Point N → M) = 0 := by ext; simp [diff]

end

omit [Fintype ι] in
theorem diff_total (h : diff i f = 0) (x : Point N) (c : ZMod (N i)) :
    f x = f (put x i c) := by
  have he := arc_diff i c f x
  rw [h,arc_apply_zero (by simp)] at he
  exact sub_eq_zero.mp he.symm

omit [Fintype ι]

theorem loop_apply_zero (h : ∀ v : ZMod (N i), f (put x i v) = 0) :
    loopSum i f x = 0 := sum_eq_zero (fun _ _ => h _)

theorem loop_comm (h : i ≠ j) (f : Point N → M) :
    loopSum i (loopSum j f) = loopSum j (loopSum i f) := by
  funext x
  simp only [loopSum,put_swap x _ _ h]
  rw [sum_comm]

theorem loop_invariant (i : ι) (f : Point N → M) : diff i (loopSum i f) = 0 := by
  funext x
  rw [diff,← put_step,loop_const,sub_self,Pi.zero_apply]

theorem flat_loop_zero (h : diff i f = 0) (c : ZMod (N i))
    (hc : ∀ x, f (put x i c) = 0) : f = 0 := by
  funext x
  exact (diff_total h x c).trans (hc x)

end Exciton.Boreas.Vortex
