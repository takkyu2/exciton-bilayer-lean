module

public import Exciton.HeatEntries

/-! Diagonal shifts and strict positivity of transfer entries. -/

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

def entryShift (A : Mat I) := ∑ i, |(A i i).re|

theorem entry_shifted (ha : A.IsHermitian) (ho : ∀ i j, i ≠ j → 0 ≤ A i j) :
    ∀ i j, 0 ≤ (A + entryShift A • (1:Mat I)) i j := by
  intro i j
  by_cases h : i = j
  · subst j
    have hi := Complex.conj_eq_iff_im.mp (ha.apply i i)
    have hs : -(A i i).re ≤ entryShift A :=
      (neg_le_abs _).trans (single_le_sum (f := fun k => |(A k k).re|)
        (fun _ _ => abs_nonneg _) (mem_univ i))
    simp [Matrix.add_apply,Matrix.smul_apply,Complex.nonneg_iff,hi]
    linarith
  simpa [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_ne h] using ho i j h

theorem entry_heat (ha : A.IsHermitian) (ho : ∀ i j, i ≠ j → 0 ≤ A i j) (i j : I) :
    0 ≤ exp A i j ∧ (i = j ∨ 0 < A i j → 0 < exp A i j) := by
  have ht := entry_shifted ha ho
  let D := A + entryShift A • (1:Mat I)
  have he : exp A = Real.exp (-entryShift A) • exp D := by
    calc
      _ = exp ((-entryShift A) • (1:Mat I) + D) := by
        rw [show (-entryShift A) • (1:Mat I) + D = A by unfold D; rw [neg_smul]; abel]
      _ = _ := by
        rw [Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _),
          exp_real_one,Matrix.smul_mul,Matrix.one_mul]
  have hp : 0 < (Real.exp (-entryShift A):ℂ) := by exact_mod_cast Real.exp_pos _
  rw [he,← Complex.coe_smul,Matrix.smul_apply,smul_eq_mul]
  refine ⟨mul_nonneg hp.le ((ht i j).trans (entry_one ht i j)),fun h => mul_pos hp ?_⟩
  by_cases e : i = j
  · subst j
    exact lt_of_lt_of_le zero_lt_one (entry_diag ht i)
  have hh : 0 < D i j := by
    simpa [D,Matrix.smul_apply,Matrix.one_apply_ne e] using h.resolve_left e
  exact hh.trans_le (entry_one ht i j)


end Virtual

end Exciton
