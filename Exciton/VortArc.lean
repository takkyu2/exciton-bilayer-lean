module

public import Exciton.VortLine

/-! The seam term in the discrete fundamental theorem and the telescoping identities. -/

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
omit [Fintype ι]

theorem arc_diff (i : ι) (c : ZMod (N i)) (f : Point N → M) (x : Point N) :
    arcSum i c (diff i f) x = f x - f (put x i c) := by
  let g (k : ℕ) := f (put x i (c+k))
  have he (k : ℕ) : diff i f (put x i (c+k)) = g (k+1) - g k := by
    simp only [g,diff,← put_step,put_same,put_twice,Nat.cast_add,Nat.cast_one,add_assoc]
  simp only [arcSum,he]
  rw [sum_range_sub g]
  simp [g]

omit [∀ i, NeZero (N i)] in
theorem arc_sub (i : ι) (c : ZMod (N i)) (f g : Point N → M) :
    arcSum i c (f-g) = arcSum i c f - arcSum i c g := by
  funext x; simp only [arcSum,Pi.sub_apply,sum_sub_distrib]

end

omit [Fintype ι]
theorem loop_range (i : ι) (c : ZMod (N i)) (f : Point N → M) (x : Point N) :
    loopSum i f x = ∑ k ∈ range (N i), f (put x i (c+k)) := by
  let e : ZMod (N i) ≃ Fin (N i) := Equiv.ofBijective (fun z => ⟨z.val,z.val_lt⟩)
    ⟨fun _ _ h => ZMod.val_injective _ (congrArg Fin.val h),fun k =>
      ⟨(k.val : ZMod (N i)),Fin.ext (ZMod.val_natCast_of_lt k.isLt)⟩⟩
  rw [← Fin.sum_univ_eq_sum_range (fun k => f (put x i (c+k))),← e.sum_comp]
  simp only [e,Equiv.ofBijective_apply,ZMod.natCast_zmod_val]
  exact (Equiv.sum_comp (Equiv.addLeft c) (fun t => f (put x i t))).symm

theorem loop_diff (i : ι) (f : Point N → M) : loopSum i (diff i f) = 0 := by
  funext x
  simp only [loopSum,diff,← put_step,put_same,put_twice,sum_sub_distrib,Pi.zero_apply]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight 1) (fun a => f (put x i a)))

theorem loop_sub (i : ι) (f g : Point N → M) :
    loopSum i (f-g) = loopSum i f - loopSum i g := by
  funext x; simp only [loopSum,Pi.sub_apply,sum_sub_distrib]

def seamAt (i : ι) (c : ZMod (N i)) (f : Point N → M) (x : Point N) :=
  if x i+1 = c then f x else 0

theorem diff_arc (i : ι) (c : ZMod (N i)) (f : Point N → M) :
    diff i (arcSum i c f) = f - seamAt i c (loopSum i f) := by
  funext x
  have hx : (x+Torus.unit N i) i = x i+1 := tip_dir x i
  let g (k : ℕ) := f (put x i (c+k))
  have he : g (x i-c).val = f x := by simp [g]
  have hh : x i+1=c ↔ (x i-c).val+1 = N i := by
    rw [← sub_eq_zero,add_sub_right_comm,← ZMod.val_eq_zero,Plane.plus_one_val]
    split <;> omega
  simp only [diff,arcSum,hx,put_skip,add_sub_right_comm,Plane.plus_one_val,
    Pi.sub_apply,seamAt,hh]
  by_cases h : (x i-c).val+1 = N i
  · simp only [h,ite_true,range_zero,sum_empty]
    rw [loop_range i c,← congrArg range h,sum_range_succ]
    change 0 - ∑ k ∈ range (x i-c).val, g k = f x - ((∑ k ∈ range (x i-c).val, g k)+g (x i-c).val)
    rw [he]
    abel
  simp only [h,ite_false,sum_range_succ,add_sub_cancel_left,sub_zero]
  exact he

end Exciton.Boreas.Vortex
