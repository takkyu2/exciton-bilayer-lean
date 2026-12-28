module

public import Exciton.BorealField

/-! Spatial restrictions of a field and their quadratic norms. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas
set_option backward.isDefEq.respectTransparency false

open Torus Glaze
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s h m n : ℕ} {A : ι → ℝ} {u v : Point N → ℝ}

variable {p q w : Wind N} {k : Slot ι} {S T : Finset (Point N)}
    {X Y Z : Wind N →ₗ[ℝ] Wind N} {l b : List (Wind N)}


def sizeAt (p : Wind N) (x : Point N) := ∑ k, (col p k x)^2

def part (S : Finset (Point N)) (p : Wind N) := ∑ x ∈ S, sizeAt p x

def localSq (o : Point N) (r : ℕ) (p : Wind N) := part (ball o r) p

def trim (S : Finset (Point N)) : Wind N →ₗ[ℝ] Wind N :=
  weight fun x => if x ∈ S then 1 else 0

omit [∀ i, NeZero (N i)] [DecidableEq ι] in
theorem size_nn (p : Wind N) (x : Point N) : 0 ≤ sizeAt p x :=
  sum_nonneg fun _ _ => sq_nonneg _

omit [∀ i, NeZero (N i)] [DecidableEq ι] in
theorem part_nn (S : Finset (Point N)) (p : Wind N) : 0 ≤ part S p :=
  sum_nonneg fun _ _ => size_nn ..

omit [∀ i, NeZero (N i)] [DecidableEq ι] in
theorem part_inc (h : S ⊆ T) (p : Wind N) : part S p ≤ part T p :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => size_nn ..

theorem part_all (p : Wind N) : part univ p = ‖p‖^2 := (wind_norm p).symm

theorem size_sum (p : Wind N) : ∑ x, sizeAt p x = ‖p‖^2 := part_all p

theorem part_le (S : Finset (Point N)) (p : Wind N) : part S p ≤ ‖p‖^2 :=
  (part_inc (subset_univ S) p).trans_eq (part_all p)

theorem local_cols (o : Point N) (r : ℕ) (p : Wind N) :
    localSq o r p = ∑ k, mass o r (col p k) := by
  unfold localSq mass part sizeAt
  rw [sum_comm]

omit [∀ i, NeZero (N i)] [DecidableEq ι] in
theorem size_weight (u : Point N → ℝ) (p : Wind N) (x : Point N) :
    sizeAt (weight u p) x = u x ^ 2 * sizeAt p x := by
  simp only [sizeAt,col_weight,mul_pow,mul_sum]

theorem norm_weight (u : Point N → ℝ) (p : Wind N) :
    ‖weight u p‖^2 = ∑ x, u x ^ 2 * sizeAt p x := by
  rw [← size_sum]
  simp only [size_weight]

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem col_trim (S : Finset (Point N)) (p : Wind N) (k : Slot ι) (x : Point N) :
    col (trim S p) k x = if x ∈ S then col p k x else 0 := by
  rw [trim,col_weight]; split <;> simp

theorem trim_norm (S : Finset (Point N)) (p : Wind N) : ‖trim S p‖^2 = part S p := by
  rw [trim,norm_weight,part]
  simp [ite_pow,ite_mul]

end Exciton.Boreas
