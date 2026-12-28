module

public import Exciton.CoupledPassWord

/-! Cost of replacing the two words on either side of the heat by their joint harmonic. -/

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

namespace Zone
variable (h : Zone n v g κ)
include h

theorem mark_cost (R : Mat (Pair n)) (w : List Moment) (hs : signed w = 0) :
    ‖(exp (gas n v g) * (R * raw n v g κ w)).trace -
      (exp (gas n v g) * (R * target n v κ w)).trace‖ ≤
    (exp (gas n v g)).trace.re * (‖R‖ * (200 * 32^w.length * jitter n v g κ * (1+duration w))) := by
  rw [← trace_sub,← Matrix.mul_sub,← Matrix.mul_sub,closed_time w hs]
  exact (tail_right (gas_adj ..) h.gas_positive _ _).trans (by
    have hp := h.gas_positive
    gcongr
    exact h.flight_cost w)

theorem slide_cost (R : Mat (Pair n)) (a d : List Moment) :
    ‖(R * (raw n v g κ a * exp (gas n v g) * raw n v g κ d)).trace -
      (exp (gas n v g) * (R * raw n v g κ (a++d))).trace‖ ≤
    (exp (gas n v g)).trace.re * (‖R‖ * (4096 * 32^(a++d).length * jitter n v g κ)) := by
  have hp := h.gas_positive
  have he := h.jitter_pos
  rw [raw_append,Matrix.mul_assoc (raw n v g κ a),← Matrix.mul_assoc R,
    trace_mul_comm (R * _),Matrix.mul_assoc (exp _),← Matrix.mul_assoc R]
  apply (h.raw_passes d (R * raw n v g κ a)).trans
  rw [List.length_append,pow_add,show (4096:ℝ) * (32^a.length * 32^d.length) * jitter n v g κ =
     32^a.length * (32^d.length * (4096 * jitter n v g κ)) by ring,← mul_assoc ‖R‖]
  gcongr
  · exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left ((h.raw_norm a).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _)) (norm_nonneg _))
  · norm_num

theorem slice_cost (R : Mat (Pair n)) (a d : List Moment) (hs : signed (a++d) = 0) :
    ‖(R * (raw n v g κ a * exp (gas n v g) * raw n v g κ d)).trace -
      (exp (gas n v g) * (R * target n v κ (a++d))).trace‖ ≤
    (exp (gas n v g)).trace.re * (‖R‖ *
      (4296 * 32^(a++d).length * jitter n v g κ * (1+duration (a++d)))) := by
  apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ _ _)
  apply (add_le_add (h.slide_cost R a d) (h.mark_cost R _ hs)).trans
  rw [← mul_add,← mul_add]
  have hp := h.gas_positive
  have he := h.jitter_pos
  gcongr
  linarith [mul_nonneg (show 0 ≤ (32:ℝ)^(a++d).length * jitter n v g κ by positivity)
    (duration_ge (a++d))]

end Zone

end Coupled

end Exciton
