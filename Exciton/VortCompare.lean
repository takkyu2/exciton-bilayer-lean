module

public import Exciton.VortPeriod

/-! Exact comparison of compact primitives with integer lifts, without a residual harmonic field. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

variable {a k : ι} {q : Faces N} {b b' : ι → Point N → ℝ} {w : ℕ}

variable {M : Type} [AddCommGroup M] {d : ι → Point N → M} {u v : Lines N}

omit [DecidableEq ι] [Fintype ι] [∀ i, NeZero (N i)] in
theorem boxed.sub {f g : Point N → M} (h : boxed o r f) (h' : boxed o r g) :
    boxed o r (f-g) := by
  intro x i hx
  rw [Pi.sub_apply,h x i hx,h' x i hx,sub_self]

omit [DecidableEq ι] [Fintype ι] [∀ i, NeZero (N i)] in
theorem boxed.mono {f : Point N → M} (h : boxed o r f) (he : r ≤ s) :
    boxed o s f := fun x i hx => h x i (lt_of_le_of_lt he hx)

omit [Fintype ι] in
theorem closedLine.compact (h : closedLine d) (hf : fits N r) (hb : ∀ k, boxed o r (d k))
    (hij : i ≠ j) : ∃ f, delta f = d ∧ boxed o (r+1) f := by
  refine ⟨_,?_,(hb i).arc i⟩
  funext k
  change diff k (arcSum i (notch o r i) (d i)) = _
  by_cases hk : k = i
  · subst k
    have hl : loopSum i (d i) = 0 := by
      refine flat_loop_zero ?_ (notch o r j) (fun x => loop_apply_zero fun v => ?_)
      · rw [diff_loop hij.symm,h j i,loop_diff]
      rw [put_swap x _ _ hij.symm,(hb i).cut hf]
    rw [diff_arc,hl]
    funext x; simp [seamAt]
  rw [diff_prefix hk,h k i]
  funext x
  rw [arc_diff,(hb k).cut hf,sub_zero]

theorem realizes.closed_sub (h : realizes b q univ) (g : realizes b' q univ) :
    closedLine (b-b') := by
  intro i j
  rw [Pi.sub_apply,Pi.sub_apply,diff_sub,diff_sub]
  funext x
  have he := (h x (mem_univ _) i j).trans (g x (mem_univ _) i j).symm
  change diff i (b j) x - diff j (b i) x = diff i (b' j) x - diff j (b' i) x at he
  simp only [Pi.sub_apply]
  linarith only [he]

def represents (q : Faces N) (b : Edges N) :=
  ∃ (u : Lines N) (f : Point N → ℝ), curl u = q ∧ b = castLines u + delta f

omit [DecidableEq ι] [Fintype ι] [∀ i, NeZero (N i)] in
theorem boxed.cast {u : Lines N} (h : boxed o r (u i)) : boxed o r (castLines u i) := by
  intro x j hx
  rw [castLines,h x j hx,Int.cast_zero]

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem represents.int (u : Lines N) : represents (curl u) (castLines u) :=
  ⟨u,0,rfl,by rw [show delta (0 : Point N → ℝ) = 0 from funext fun k => diff_zero k,add_zero]⟩

end Exciton.Boreas.Vortex
