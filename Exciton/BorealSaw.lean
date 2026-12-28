module

public import Exciton.BorealLap

/-! Bound a slice by the mean and the variation in the transverse direction. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas
set_option backward.isDefEq.respectTransparency false

open Torus Glaze
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s h m n : ℕ} {A : ι → ℝ} {u v : Point N → ℝ}


def tooth (i : ι) (z : ZMod (N i)) (x : Point N) : ℝ := ↑(x i-z).val

def slice (u : Point N → ℝ) (i : ι) (z : ZMod (N i)) :=
  ∑ x, if x i = z then (u x)^2 else 0

def variation (u : Point N → ℝ) (i : ι) :=
  ∑ x, |fd (fun y => (u y)^2) i x|

omit [Fintype ι] in
theorem tooth_bd (i : ι) (z : ZMod (N i)) (x : Point N) :
    bd (tooth i z) i x = (if x i = z then (N i:ℝ) else 0) - 1 := by
  let a := x i - 1 - z
  have ha : a+1 = x i-z := by dsimp [a]; abel
  have hv := Plane.plus_one_val a
  rw [ha] at hv
  rw [bd,tooth,tooth,Pi.sub_apply,Torus.unit,Pi.single_eq_same]
  change (a.val:ℝ) - ↑(x i-z).val = _
  by_cases hx : x i = z
  · rw [ite_eq_left hx]
    rw [hx,sub_self,ZMod.val_zero] at hv
    split at hv
    · next he => rw [hx,sub_self,ZMod.val_zero,Nat.cast_zero]; linarith only [show (a.val:ℝ)+1=N i by exact_mod_cast he]
    omega
  rw [ite_eq_right hx]
  split at hv
  · exact False.elim (hx (sub_eq_zero.mp (ZMod.val_injective _ (hv.trans ZMod.val_zero.symm))))
  rw [hv,Nat.cast_add,Nat.cast_one]
  ring

theorem slice_le (u : Point N → ℝ) (i : ι) (z : ZMod (N i)) :
    N i * slice u i z ≤ (∑ x, (u x)^2) + N i * variation u i := by
  have hh := adj i (fun x => (u x)^2) (tooth i z)
  have he : ∑ x, fd (fun x => (u x)^2) i x * tooth i z x =
      N i * slice u i z - (∑ x, (u x)^2) := by
    rw [hh,slice,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by rw [tooth_bd]; split <;> ring
  rw [← sub_le_iff_le_add',← he,variation,mul_sum]
  apply sum_le_sum
  intro x _
  rw [mul_comm (N i:ℝ)]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_of_nonneg (show 0 ≤ tooth i z x from Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (ZMod.val_lt _).le) (abs_nonneg _)

end Exciton.Boreas
