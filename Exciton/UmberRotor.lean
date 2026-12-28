module

public import Exciton.UmberUnits

/-! Ordinary conjugation of the two-register harmonics. -/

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

theorem arc_real (n : ℕ) (κ : ℝ) (b : Bool) :
    bar (arc n κ b) = arc n κ b := by
  have he : bar (leftUp n) = leftUp n := by
    ext i j
    simp [leftUp,kroneckerMap_apply,rise,Matrix.one_apply,apply_ite (starRingEnd ℂ)]
  cases b <;> simp [arc,ladder,he]

theorem axis_real (n : ℕ) (b : Bool) : bar (axis n b) = axis n b := by
  cases b <;> ext i j <;>
    simp [axis,leftZ,rightZ,kroneckerMap_apply,zed,Matrix.one_apply,
      Matrix.diagonal_apply,apply_ite (starRingEnd ℂ)]

theorem wave_real (n : ℕ) (κ : ℝ) (q : ℤ) : bar (wave n κ q) = wave n κ q := by
  have he (b : Bool) (k : ℕ) : bar (arc n κ b ^ k) = arc n κ b ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,bar_mul,ih,arc_real]
  exact he _ _

theorem phase_bar (t : ℝ) (q : ℤ) : conj (phase t q) = phase (-(t:ℂ)) q := by
  simp [phase,← Complex.exp_conj]

theorem rotor_real (n : ℕ) (κ t : ℝ) :
    bar (rotor n κ t) = rotor n κ (-(t:ℂ)) := by
  simp only [rotor,bar_sum,bar_csmul,phase_bar,wave_real]

end Coupled

end Exciton
