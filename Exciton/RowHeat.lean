module

public import Exciton.LayerMask
public import Exciton.Mark

/-! Ordered layers and transmission of a conserved insertion until the first empty slice. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Cascade

open Cold Magnet Virtual Circuit Defect Thermal Embed Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {I T ι : Type} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
    [Fintype ι] [DecidableEq ι] {n d L : ℕ} {G : Links T ι}
    {A B X : Mat I} {M Q : Fin n → Mat I}

def row : {n : ℕ} → (Fin n → Mat I) → Mat I
  | 0, _ => 1
  | _+1, M => M 0 * row (Fin.tail M)

theorem row_const (n : ℕ) (A : Mat I) : row (fun _ : Fin n => A) = A^n := by
  induction n with
  | zero => simp [row]
  | succ n ih => rw [row,pow_succ',← ih]; rfl

theorem row_diff {M : ℂ → Fin n → Mat I}
    (h : ∀ j, Differentiable ℂ fun z => M z j) :
    Differentiable ℂ fun z => row (M z) := by
  induction n with
  | zero => exact differentiable_const _
  | succ n ih =>
    simp_rw [row]
    exact (h 0).mul (ih (M:=fun z => Fin.tail (M z)) (fun j => h j.succ))

theorem row_le [Nonempty I] {c : Fin n → ℝ} (h : ∀ j, ‖M j‖ ≤ Real.exp (c j)) :
    ‖row M‖ ≤ Real.exp (∑ j, c j) := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    rw [row,Fin.sum_univ_succ,Real.exp_add]
    exact (norm_mul_le ..).trans (mul_le_mul (h 0)
      (ih (M:=Fin.tail M) (c:=fun j => c j.succ) (fun j => h j.succ))
        (norm_nonneg _) (Real.exp_pos _).le)

theorem blocked {M Q : Fin (n+1) → Mat I}
    (h : ∀ i j : Fin (n+1), i.val + 1 = j.val →
      Q i * M i * M j = M i * (Q j * M j))
    (k : Fin (n+1)) (hk : Q k = 0) : Q 0 * row M = 0 := by
  induction n with
  | zero =>
    rw [show (0:Fin (0+1)) = k from by omega,hk,Matrix.zero_mul]
  | succ n ih =>
    cases k using Fin.cases with
    | zero => rw [hk,Matrix.zero_mul]
    | succ k =>
      have hh := ih (M:=Fin.tail M) (Q:=Fin.tail Q)
        (fun i j h' => h i.succ j.succ (by simp; omega)) k hk
      rw [row,← Matrix.mul_assoc] at hh
      rw [row,row,← Matrix.mul_assoc,← Matrix.mul_assoc]
      erw [h 0 (Fin.succ 0) rfl,
        Matrix.mul_assoc,hh,Matrix.mul_zero]

end Cascade

end Exciton
