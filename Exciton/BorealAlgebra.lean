module

public import Exciton.BorealShrink

/-! Linearity of the constraints on future background fields. -/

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


section
omit [Fintype ι] [∀ i, NeZero (N i)] [DecidableEq ι]

@[simp] theorem col_zero (k : Slot ι) (x : Point N) : col (0 : Wind N) k x = 0 := rfl

@[simp] theorem col_add (p q : Wind N) (k : Slot ι) (x : Point N) :
    col (p+q) k x = col p k x + col q k x := rfl

@[simp] theorem col_sub (p q : Wind N) (k : Slot ι) (x : Point N) :
    col (p-q) k x = col p k x - col q k x := rfl

@[simp] theorem col_smul (a : ℝ) (p : Wind N) (k : Slot ι) (x : Point N) :
    col (a • p) k x = a * col p k x := rfl

end

section
omit [∀ i, NeZero (N i)] [Fintype ι]

theorem closed_zero (A : ι → ℝ) (x : Point N) : ClosedAt A 0 x := by
  simp [ClosedAt,fd,mainCol]

theorem ClosedAt.add (hp : ClosedAt A p x) (hq : ClosedAt A q x) : ClosedAt A (p+q) x := by
  constructor
  · intro i j
    have he := hp.1 i j
    have ht := hq.1 i j
    simp only [fd,mainCol,col_add] at he ht ⊢
    linarith
  intro k i
  simp only [fd,col_add]
  exact add_sub_add_comm .. |>.trans (add_eq_zero_iff_eq_neg.mpr
    (by rw [show col p _ _ - _ = 0 from hp.2 k i,show col q _ _ - _ = 0 from hq.2 k i,neg_zero]))

theorem ClosedAt.smul (hp : ClosedAt A p x) (a : ℝ) : ClosedAt A (a • p) x := by
  constructor
  · intro i j
    have he := congrArg (a * ·) (hp.1 i j)
    simp only [fd,mainCol,col_smul] at he ⊢
    linarith
  intro k i
  simp only [fd,col_smul,← mul_sub]
  exact mul_eq_zero_of_right _ (hp.2 k i)

theorem ClosedAt.sub (hp : ClosedAt A p x) (hq : ClosedAt A q x) : ClosedAt A (p-q) x := by
  simpa [sub_eq_add_neg] using hp.add (hq.smul (-1))

end

omit [∀ i, NeZero (N i)] in
theorem div_add (A : ι → ℝ) (p q : Wind N) (x : Point N) :
    divg A (p+q) x = divg A p x + divg A q x := by
  simp only [divg,bd,mainCol,col_add,add_sub_add_comm,mul_add,sum_add_distrib]

omit [∀ i, NeZero (N i)] in
theorem div_smul (A : ι → ℝ) (p : Wind N) (a : ℝ) (x : Point N) :
    divg A (a • p) x = a * divg A p x := by
  simp only [divg,bd,mainCol,col_smul,← mul_sub,mul_sum,mul_left_comm a]

omit [∀ i, NeZero (N i)] in
theorem div_sub (A : ι → ℝ) (p q : Wind N) (x : Point N) :
    divg A (p-q) x = divg A p x - divg A q x := by
  rw [sub_eq_add_neg,div_add,← neg_one_smul ℝ q,div_smul,neg_one_mul,sub_eq_add_neg]

end Exciton.Boreas
