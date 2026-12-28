module

public import Exciton.CoupledFields

/-! A common transverse normalization and error budget for every spin component. -/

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

open Thermal Defect
variable {v g : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]
  {A B D H P Q V : Mat I} {r a : ℝ}

variable {κ ε : ℝ}
open Fermi

/-- Choice of the transverse scale. The parameter v is the center of the total
longitudinal spin. The inverse temperature is already included in g. -/
structure Zone (n : ℕ) (v g κ : ℝ) : Prop where
  tilt : 0 < v
  cap : v ≤ n
  pos : 0 < g
  scale : 0 < κ
  length : κ*(n+1:ℝ) ≤ 4
  transverse : κ^2*((n+1:ℝ)^2 - v^2) = 4

def err (n : ℕ) (v g κ : ℝ) := κ * (1 + Real.sqrt (2*noise n g) + Real.sqrt (loss n v g))
def arc (n : ℕ) (κ : ℝ) (d : Bool) := κ • ladder n true d

namespace Zone
variable (h : Zone n v g κ)
include h

theorem gas_positive : 0 < (exp (gas n v g)).trace.re := gas_pos h.pos.le h.tilt.le h.cap

theorem small : κ ≤ err n v g κ := by
  unfold err
  exact le_mul_of_one_le_right h.scale.le (by linarith [Real.sqrt_nonneg (2*noise n g),Real.sqrt_nonneg (loss n v g)])

theorem error_pos : 0 < err n v g κ := h.scale.trans_le h.small

theorem bound {A : Mat (Pair n)} (ha : ‖A‖ ≤ n+1) : ‖κ • A‖ ≤ 4 := by
  rw [norm_smul,Real.norm_of_nonneg h.scale.le]
  exact (mul_le_mul_of_nonneg_left ha h.scale.le).trans h.length

theorem arc_bound (d : Bool) : ‖arc n κ d‖ ≤ 4 := h.bound (ladder_norm _ _ _)

theorem target_bound : |κ*v/2| ≤ 2 := by
  rw [abs_of_nonneg (by have := h.tilt; have := h.scale; positivity)]
  have := mul_le_mul_of_nonneg_left h.cap h.scale.le
  linarith [h.length,h.scale]

theorem mag_noise : rms (gas n v g) (drift n v) ≤ Real.sqrt (2*noise n g) := by
  exact Real.sqrt_le_sqrt ((drift_cost h.pos h.tilt.le h.cap).trans
    (by linarith [noise_ge n h.pos.le]))

theorem step_noise (d : Bool) : rms (gas n v g) (plus n d) ≤ Real.sqrt (2*noise n g) := by
  have ht := concentration h.pos h.tilt.le h.cap
  dsimp only at ht
  have h₁ := scatter_ge (gas_adj n v g) (stepUp n)
  have h₂ := scatter_ge (gas_adj n v g) (stepUp n)ᴴ
  have h₃ := scatter_ge (gas_adj n v g) (drift n v)
  exact Real.sqrt_le_sqrt (by cases d <;> simp only [plus,Bool.false_eq_true,ite_true,ite_false] <;>
    linarith)

theorem local_noise (i : Bool) :
    rms (gas n v g) (dev (axis n i) v) ≤ Real.sqrt (loss n v g) := by
  obtain ⟨hl,hr⟩ := each_cost h.pos h.tilt h.cap
  cases i
  · exact Real.sqrt_le_sqrt hr
  exact Real.sqrt_le_sqrt hl

theorem compare_axis (i : Bool) :
    rms (gas n v g) (κ • axis n i - (κ*v/2) • (1:Mat (Pair n))) ≤ err n v g κ := by
  rw [show κ • axis n i - (κ*v/2) • (1:Mat (Pair n)) = (κ/2) • dev (axis n i) v by
    rw [dev]; module,rms_smul (gas_adj ..),abs_of_pos (half_pos h.scale)]
  apply le_trans (mul_le_mul_of_nonneg_left (h.local_noise i) (half_pos h.scale).le)
  unfold err
  have := h.scale
  nlinarith [Real.sqrt_nonneg (2*noise n g),Real.sqrt_nonneg (loss n v g)]

theorem compare_side (i d : Bool) :
    rms (gas n v g) (κ • ladder n i d - arc n κ d) ≤ err n v g κ := by
  rw [arc,← smul_sub,rms_smul (gas_adj ..),abs_of_pos h.scale]
  rcases ladder_side n i d with he|he
  · rw [he,sub_self]
    simpa [rms,scatterSq] using h.error_pos.le
  rw [he,sub_right_comm,sub_self,zero_sub,rms,scatter_neg]
  apply le_trans (mul_le_mul_of_nonneg_left (h.step_noise d) h.scale.le)
  unfold err
  exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg (loss n v g)]) h.scale.le

end Zone

end Coupled

end Exciton
