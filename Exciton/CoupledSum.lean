module

public import Exciton.CoupledTilt

/-! The complete two-spin partition function indexed by total spin j and depth p, without dropping any weight. -/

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

def distance (n k : ℕ) := (k-n)+(n-k)

theorem abs_sector (z : ℂ) (hk : k ≤ 2*n) :
    heat n k z = ∑ j ∈ range (n+1), if distance n k ≤ j then price j z else 0 := by
  have he : (range (n+1)).filter (fun j => distance n k ≤ j) = Icc (distance n k) n := by
    ext j
    simp only [mem_filter,mem_range,mem_Icc]
    omega
  have hm : distance n k ≤ n := by unfold distance; omega
  rw [← sum_filter,he]
  rcases le_total k n with h|h
  · rw [← low_heat z hm,show n-distance n k=k by unfold distance; omega]
  rw [← high_heat z (Nat.le_succ_of_le hm),show n+distance n k=k by unfold distance; omega]

def weight (j p : ℕ) (z w : ℂ) :=
  Complex.exp (z*((j:ℂ)*(j+1)) + w*((j:ℂ)-p))

theorem to_depth (z w : ℂ) (hj : m ≤ n) :
    (∑ k ∈ range (2*n+1), Complex.exp (w*((k:ℂ)-n)) *
      (if distance n k ≤ m then price m z else 0)) =
      ∑ p ∈ range (2*m+1), weight m p z w := by
  simp only [mul_ite,mul_zero,← sum_filter]
  apply sum_bij (fun k _ => n+m-k)
  · intro k hk
    simp only [mem_filter,mem_range,distance] at hk
    exact mem_range.mpr (by omega)
  · intro k hk l hl he
    simp only [mem_filter,mem_range,distance] at hk hl
    omega
  · intro p hp
    have hp' := mem_range.mp hp
    refine ⟨n+m-p,?_,by omega⟩
    simp only [mem_filter,mem_range,distance]
    omega
  intro k hk
  simp only [mem_filter,mem_range,distance] at hk
  rw [weight,price,Complex.exp_add,Nat.cast_sub (by omega : k ≤ n+m),Nat.cast_add,
    show (m:ℂ)-(n+m-k) = (k:ℂ)-n by ring,mul_comm]

theorem spin_sum (n : ℕ) (z w : ℂ) :
    (exp (tilted n z w)).trace =
      ∑ j ∈ range (n+1), ∑ p ∈ range (2*j+1), weight j p z w := by
  rw [joint_heat]
  calc
    _ = ∑ k ∈ range (2*n+1), ∑ j ∈ range (n+1), Complex.exp (w*((k:ℂ)-n)) *
        (if distance n k ≤ j then price j z else 0) := by
      apply sum_congr rfl
      intro k hk
      rw [abs_sector z (Nat.le_of_lt_succ (mem_range.mp hk)),Finset.mul_sum]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun j hj => to_depth z w (Nat.le_of_lt_succ (mem_range.mp hj))

end Coupled

end Exciton
