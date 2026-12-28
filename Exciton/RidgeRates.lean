module

public import Exciton.RidgeCost

/-! The inter-center influence matrix is small in each of the future weights. -/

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

variable {F : ℕ → Finset (Point N)} {α β γ : ℝ} {a : ι}

variable {I : Type} [Fintype I] {c : I → Point N} {π₀ : Point N → Point N}
    {Y₀ : Set (Point N)} {j₀ i₀ : I}

open Real
variable {c₀ : Point N} {f : Point N → ℝ} {G : ℕ → Finset (Point N)}

variable [DecidableEq I] {T₀ : Type} {V : I → T₀ → Wind N}
    {F₀ : I → ℕ → Finset (Point N)} {u₀ : I → Point N → ℝ}


def matrix (c : I → Point N) (n : ℕ) (j i : I) :=
  if j = i then 0 else rate n (c j) (c i)

omit [Fintype I] [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem matrix_nn (c : I → Point N) (n : ℕ) (i j : I) : 0 ≤ matrix c n j i := by
  unfold matrix rate
  split <;> positivity

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem rate_bound (h : gap n ≤ distance x y) (hs : Slow n x u) (hu : 0 < u y) :
    u x * rate n x y ≤ decay (distance x y)/32 * u y := by
  refine (mul_le_mul_of_nonneg_right (hs y).1 (exp_pos _).le).trans ?_
  rw [mul_right_comm,← exp_add]
  apply mul_le_mul_of_nonneg_right _ hu.le
  refine le_trans ?_ (decay_tail (n:=n) (x:=x) (y:=y) (by omega))
  rw [exp_le_exp]
  linarith only [range_nn n x y,Nat.cast_nonneg (α:=ℝ) n]

omit [DecidableEq I] in
theorem schur (hi : Function.Injective c) (hd : Fintype.card ι ≤ 3) :
    Bath.RowCol (fun i j => decay (distance (c i) (c j))/32) (1/2) := by
  refine ⟨fun i j => div_nonneg (decay_pos _).le (by norm_num),fun i => ?_,fun j => ?_⟩
  · rw [← sum_div]; linarith only [decay_sum hi (c i) hd]
  simp only [rev _ (c j),← sum_div]
  linarith only [decay_sum hi (c j) hd]

theorem Separated.small (h : Separated c n) (hd : Fintype.card ι ≤ 3)
    (hu : ∀ x, 0 < u x) (hs : ∀ i, Slow n (c i) u) :
    Bath.Small (matrix c n) (fun i => u (c i)) := by
  apply (schur h.inj hd).small (fun _ => hu _)
  intro i j
  unfold matrix
  split
  · rw [mul_zero]
    exact mul_nonneg (div_nonneg (decay_pos _).le (by norm_num)) (hu _).le
  next ht => exact rate_bound (h i j ht) (hs i) (hu _)

end Exciton.Boreas
