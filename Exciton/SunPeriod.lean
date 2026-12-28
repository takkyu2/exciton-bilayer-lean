module

public import Exciton.SolarCoeff
public import Exciton.SquallLattice

/-! The periodized Gaussian, its convergence and exact symmetries. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Solis
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Topology Real
variable {R L h x y t a b c u v d δ : ℝ} {n m : ℕ}


def kernel (L y : ℝ) := ∑' z : ℤ, gaussian (y + z*L)

theorem gaussian_even (y : ℝ) : gaussian (-y) = gaussian y := by rw [gaussian,gaussian,neg_sq]

theorem gauss_maj (hL : 2 ≤ L) (y : ℝ) (z : ℤ) :
    gaussian (y+(z:ℝ)*L) ≤ exp (y^2/2) * (1/2:ℝ)^z.natAbs := by
  have hh : (z.natAbs:ℝ)^2 = (z:ℝ)^2 := by
    have he := congrArg (fun t : ℤ => (t:ℝ)) (Int.natCast_natAbs z)
    simp only [Int.cast_natCast,Int.cast_abs] at he
    rw [he,sq_abs]
  have hp : (z.natAbs:ℝ) ≤ (z.natAbs:ℝ)^2 := by
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) _
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hL 2)
    (sq_nonneg (z:ℝ))
  have hu : -((y+(z:ℝ)*L)^2)/2 ≤ y^2/2 + z.natAbs*(-1) := by
    linarith only [ht,hp,hh,sq_nonneg (2*y+z*L)]
  have he : exp (-1) ≤ 1/2 := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp 1])
  refine (exp_le_exp.mpr hu).trans ?_
  rw [exp_add,exp_nat_mul]
  gcongr

theorem has_kernel (hL : 2 ≤ L) (y : ℝ) :
    HasSum (fun z : ℤ => gaussian (y + z*L)) (kernel L y) := by
  have ht := summable_of_sum_le (f:=fun z : ℤ => (1/2:ℝ)^z.natAbs)
    (fun _ => by change 0 ≤ _; positivity) Glaze.int_line
  exact (Summable.of_nonneg_of_le (fun _ => (exp_pos _).le) (gauss_maj hL y)
    (ht.mul_left (exp (y^2/2)))).hasSum

theorem kernel_pos (hL : 2 ≤ L) (y : ℝ) : 0 < kernel L y := by
  have ht := (has_kernel hL y).summable
  exact lt_of_lt_of_le (exp_pos _) (ht.le_tsum 0 (fun _ _ => (exp_pos _).le))

theorem kernel_period (L : ℝ) : Function.Periodic (kernel L) L := by
  intro y
  rw [kernel,kernel,← (Equiv.addRight (1:ℤ)).tsum_eq (fun z : ℤ => gaussian (y+z*L))]
  exact tsum_congr fun z => congrArg gaussian (by
    simp only [Equiv.coe_addRight,Int.cast_add,Int.cast_one]
    ring)

theorem kernel_even (L y : ℝ) : kernel L (-y) = kernel L y := by
  rw [kernel,kernel,← (Equiv.neg ℤ).tsum_eq (fun z : ℤ => gaussian (y+z*L))]
  refine tsum_congr fun z => ?_
  rw [show (Equiv.neg ℤ) z = -z by rfl,Int.cast_neg,← gaussian_even (-y+z*L)]
  congr 1
  ring

end Exciton.Solis
