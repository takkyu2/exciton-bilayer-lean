module

public import Exciton.VortStrip

/-! Transport between two normalized line profiles with a bounded prefix. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

variable {a k : ι} {q : Faces N} {b b' : ι → Point N → ℝ} {w : ℕ}


def ramp (o : Point N) (l : ℕ) (y : Point N) (r : ℕ) (z : Point N) (s : ℕ) (i : ι) :=
  arcSum i (notch o l i) (strip y r i - strip z s i)

omit [Fintype ι] in
theorem ramp_diff (o : Point N) (l : ℕ) (y : Point N) (r : ℕ)
    (z : Point N) (s : ℕ) (i : ι) :
    diff i (ramp o l y r z s i) = strip y r i - strip z s i := by
  rw [ramp,diff_arc,loop_sub,strip_total,strip_total,sub_self]
  funext x
  simp [seamAt]

omit [Fintype ι] in
theorem ramp_bound (o : Point N) (l : ℕ) (y : Point N) (r : ℕ)
    (z : Point N) (s : ℕ) (i : ι) (x : Point N) : |ramp o l y r z s i x| ≤ 2 := by
  have hu (v : Point N) (t : ℕ) :
      0 ≤ arcSum i (notch o l i) (strip v t i) x ∧
      arcSum i (notch o l i) (strip v t i) x ≤ 1 := by
    refine ⟨sum_nonneg fun _ _ => strip_nn ..,?_⟩
    have he := congrFun (strip_total v t i) x
    rw [loop_range i (notch o l i)] at he
    exact (sum_le_sum_of_subset_of_nonneg (range_mono (ZMod.val_lt _).le)
      (fun _ _ _ => strip_nn ..)).trans he.le
  rw [ramp,arc_sub,Pi.sub_apply,abs_le]
  constructor <;> linarith only [(hu y r).1,(hu y r).2,(hu z s).1,(hu z s).2]

theorem ramp_out (h : distance o y + r ≤ l) (h' : distance o z + s ≤ l)
    (hx : l+1 < Plane.rad (x i-o i)) : ramp o l y r z s i x = 0 := by
  unfold ramp arcSum
  apply sum_eq_zero
  intro k hk
  have he := outside_arc hx (mem_range.mp hk)
  have ha : l < Plane.rad (put x i (notch o l i+(k:ZMod (N i))) i-o i) := by
    rwa [put_same]
  rw [Pi.sub_apply,strip_out h ha,strip_out h' ha,sub_zero]

end Exciton.Boreas.Vortex
