module

public import Exciton.CoupledPass

/-! Transporting any component of either spin through the thermal cut. -/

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

theorem arc_speed (d : Bool) :
    rms (gas n v g) (bracket (gas n v g) (arc n κ d)) ≤ 640*jitter n v g κ := by
  have he := h.short_time d 1
  norm_num at he
  exact he

theorem arc_passes (d : Bool) :
    Passes (gas n v g) (arc n κ d) (3840*jitter n v g κ) := by
  have ha := gas_adj n v g
  have hc : (bracket (gas n v g) (arc n κ d))ᴴ =
      -bracket (gas n v g) (arc n κ (!d)) := by
    rw [bracket_def,bracket_def,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,
      ha.eq,arc_adj,neg_sub]
  have he : rms (gas n v g) (bracket (gas n v g) (arc n κ d))ᴴ ≤ 640*jitter n v g κ := by
    rw [hc,rms,scatter_neg]
    exact h.arc_speed _
  exact (passes_by_deriv ha h.gas_positive (h.arc_speed d) he).mono h.gas_positive (by linarith)

theorem field_passes (x : Letter) :
    Passes (gas n v g) (x.value n κ) (4096*jitter n v g κ) := by
  have hh := gas_adj n v g
  have hp := h.gas_positive
  have hj := h.jitter_pos
  cases x with
  | hop i d =>
    have he : rms (gas n v g) (κ • ladder n i d - arc n κ d)ᴴ ≤ err n v g κ := by
      rw [conjTranspose_sub,conjTranspose_smul,star_trivial,ladder_adj,arc_adj]
      exact h.compare_side i (!d)
    exact ((h.arc_passes d).approx hh hp (h.compare_side i d) he).mono hp (by linarith [h.err_le])
  | pole i =>
    have he : rms (gas n v g) (κ • axis n i - (κ*v/2) • (1:Mat (Pair n)))ᴴ ≤
        err n v g κ := by
      rw [conjTranspose_sub,conjTranspose_smul,star_trivial,conjTranspose_smul,star_trivial,
        (axis_adj ..).eq,conjTranspose_one]
      exact h.compare_axis i
    have hk := passes_exact hp ((Commute.one_right _).smul_right (κ*v/2))
    exact (hk.approx hh hp (h.compare_axis i) he).mono hp (by linarith [h.err_le])

end Zone

end Coupled

end Exciton
