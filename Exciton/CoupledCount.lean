module

public import Exciton.CoupledLevel

/-! Counting the pair-number sectors at and on either side of zero magnetization. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Coupled

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {n k m : ℕ} {t s b c u : ℝ} {z w : ℂ}

theorem trace_sector (n k : ℕ) :
    (mask n k).trace = ((univ.filter (fun i : Pair n => level i = k)).card : ℂ) := by
  simp [mask,trace]

theorem mask_high (n m : ℕ) :
    (mask n (n+m)).trace = ((n+1-m:ℕ):ℂ) := by
  rw [trace_sector]
  congr 1
  rw [← card_range (n+1-m)]
  apply card_bij (fun i _ => i.1.val - m)
  · intro i hi
    have hx := (mem_filter.mp hi).2
    unfold level at hx
    exact mem_range.mpr (by omega)
  · intro i hi j hj he
    have h₁ := (mem_filter.mp hi).2
    have h₂ := (mem_filter.mp hj).2
    unfold level at h₁ h₂
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  intro j hj
  have he := mem_range.mp hj
  refine ⟨(⟨m+j,by omega⟩,⟨n-j,by omega⟩),mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩ <;>
    simp only [level] <;> omega

theorem mask_low (hk : k ≤ n) :
    (mask n k).trace = ((k+1:ℕ):ℂ) := by
  rw [trace_sector]
  congr 1
  rw [← card_range (k+1)]
  apply card_bij (fun i _ => i.1.val)
  · intro i hi
    have hx := (mem_filter.mp hi).2
    unfold level at hx
    exact mem_range.mpr (by omega)
  · intro i hi j hj he
    have h₁ := (mem_filter.mp hi).2
    have h₂ := (mem_filter.mp hj).2
    unfold level at h₁ h₂
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  intro j hj
  have he := mem_range.mp hj
  refine ⟨(⟨j,by omega⟩,⟨k-j,by omega⟩),mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
  simp only [level]
  omega

theorem mask_empty (n : ℕ) : mask n (n+(n+1)) = 0 := by
  ext i j
  have he : level i ≠ n+(n+1) := by unfold level; omega
  simp only [mask,diagonal_apply,ite_eq_right he,ite_self,Matrix.zero_apply]

end Coupled

end Exciton
