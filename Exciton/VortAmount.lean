module

public import Exciton.VortSupport

/-! Pointwise bounds for the compact integer primitive without a diameter factor. -/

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


omit [Fintype ι] in
theorem arc_bound (i : ι) (c : ZMod (N i)) (f : Point N → ℤ) (x : Point N) :
    |arcSum i c f x| ≤ loopSum i (fun y => |f y|) x := by
  rw [arcSum,loop_range i c]
  exact (abs_sum_le_sum_abs ..).trans
    (sum_le_sum_of_subset_of_nonneg (range_mono (ZMod.val_lt _).le) fun _ _ _ => abs_nonneg _)

theorem arc_total (i : ι) (c : ZMod (N i)) (f : Point N → ℤ) (x : Point N) :
    |arcSum i c f x| ≤ ∑ y, |f y| := by
  refine (arc_bound i c f x).trans ?_
  unfold loopSum
  refine sum_le_sum_of_injOn (s:=univ) (t:=univ) (g:=fun y => |f y|) (put x i) ?_ (subset_univ _) (fun _ _ => le_rfl)
    (fun _ _ _ => abs_nonneg _)
  intro t _ v _ he
  simpa using congrFun he i

theorem gutter_total (o : Point N) (r : ℕ) (q : Faces N) (h : i ≠ j) (x : Point N) :
    |gutter o r q i j x| ≤ ∑ y, |q y i j| := by
  classical
  let p : Faces N := fun y k a => |q y k a|
  refine (arc_bound j (notch o r j) (loopSum i (plaq q i j)) x).trans
    (le_trans (b:=loopSum j (loopSum i (plaq p i j)) x) ?_ ?_)
  · exact sum_le_sum fun _ _ => abs_sum_le_sum_abs ..
  rw [loop_flux p _ h]
  apply sum_le_sum
  intro y _
  split
  · exact le_rfl
  exact abs_nonneg _

theorem plaq_total (q : Faces N) (i j : ι) :
    (∑ y, |q y i j|) ≤ (mag q : ℤ) := by
  unfold mag
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro x _
  rw [← Int.natCast_natAbs]
  apply Int.ofNat_le.mpr
  exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    ((single_le_sum (f:=fun k => (q x i k).natAbs^2) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
    (single_le_sum (f:=fun a => ∑ k, (q x a k).natAbs^2) (fun _ _ => Nat.zero_le _) (mem_univ i)))

theorem primitive_bound (o : Point N) (r : ℕ) (q : Faces N) (he : i ≠ j) (k : ι)
    (x : Point N) :
    |primitive o r q i j k x| ≤ (mag q : ℤ) := by
  by_cases hk : k = i
  · subst k
    simp only [primitive,ite_true,Pi.neg_apply,abs_neg,seamAt]
    split
    · exact (gutter_total o r q he x).trans (plaq_total q i j)
    simp
  rw [primitive_ne _ _ _ _ hk]
  exact (arc_total i _ (plaq q i k) x).trans (plaq_total q i k)

end Exciton.Boreas.Vortex
