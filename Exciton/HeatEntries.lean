module

public import Exciton.HeatSquare

/-! Exponential series for an entrywise nonnegative finite generator. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    {A B C P Q R S : Mat I} {D : Mat J} {W : Matrix I J ℂ} {G : Mat K}
    {Y : Matrix K L ℂ} {γ ρ : ℝ}

theorem entry_pow (ha : ∀ i j, 0 ≤ A i j) (n : ℕ) (i j : I) : 0 ≤ (A ^ n) i j := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero,Matrix.one_apply]
    split <;> simp
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (ih _ _) (ha _ _)

theorem entry_term (ha : ∀ i j, 0 ≤ A i j) (n : ℕ) (i j : I) :
    ((n.factorial:ℂ)⁻¹ * (A^n) i j) ≤ exp A i j := by
  let f := (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  have he := (expSeries_hasSum_exp (𝕂:=ℂ) A).map f.toAddMonoidHom f.continuous
  have hs : HasSum (fun n : ℕ => (n.factorial:ℂ)⁻¹ * (A^n) i j) (exp A i j) := by
    simp only [expSeries_apply_eq] at he
    exact he
  rw [← hs.tsum_eq]
  exact hs.summable.le_tsum n (fun m _ => mul_nonneg
    (inv_nonneg.mpr (Nat.cast_nonneg _)) (entry_pow ha _ _ _))

theorem entry_one (ha : ∀ i j, 0 ≤ A i j) (i j : I) : A i j ≤ exp A i j := by
  simpa using entry_term ha 1 i j

theorem entry_diag (ha : ∀ i j, 0 ≤ A i j) (i : I) : 1 ≤ exp A i i := by
  simpa using entry_term ha 0 i i


end Virtual

end Exciton
