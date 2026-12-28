module

public import Exciton.ReservoirWidth

/-! Explicit compact-disk approximation after scaling the number source. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Reservoir

open Filter Topology
variable {t u r s b c B a F L H K ε : ℝ} {n m k : ℕ} {z w : ℂ}

variable {T : Type} [Fintype T] {f : T → Data} {q : T → ℝ}
  {D : Data} {V ω δ η W : ℝ}

def chargeError (K L B H c e u : ℝ) :=
  Real.exp ((K+L^2)*(ratio L B H*c^2)) *
  (3*Real.exp (2*c*Real.sqrt (K*ratio L B H))*c^2*e + 3*c^3*L*u/2)

namespace Cell
variable (h : Cell D f q b B W V ω K L)
include h

theorem rescaled (t : ℝ) (z : ℂ) (hz : ‖z‖*(2*L) ≤ width f t) :
    ‖normalized D f t z - Complex.exp (z^2/4)‖ ≤
      Real.exp ((K+L^2)*(V/width f t^2*‖z‖^2)) *
        (3*Real.exp (2*‖z‖*(W/width f t))*‖z‖^2*(D.variance t/width f t^2) +
         3*‖z‖^3*L*(1/width f t)/2) := by
  have hp := h.width_pos t
  have hh := h.approximation t (z:=z/(width f t:ℂ)) (by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le,div_mul_eq_mul_div,div_le_iff₀ hp,one_mul]
    exact hz)
  rw [h.shape,norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le] at hh
  apply hh.trans_eq
  rw [show bulkVar f t = width f t^2/2 by linarith [h.width_eq t]]
  congr 1
  · congr 2
    ring
  rw [show ‖z‖/width f t*(2*W) = 2*‖z‖*(W/width f t) by ring]
  field_simp

theorem central (ht : |t| ≤ H) (hz : ‖z‖ ≤ c) (hu : c*(2*L) ≤ width f t)
    (hr : D.variance t/width f t^2 ≤ a) (he : 1/width f t ≤ ε) :
    ‖normalized D f t z - Complex.exp (z^2/4)‖ ≤ chargeError K L B H c a ε := by
  have hp := h.width_pos t
  have hm := h.L_pos
  have hc := (norm_nonneg _).trans hz
  have hk := h.K_ge
  have hl := ratio_pos hm B H
  have hv := h.volume
  have hw : 0 ≤ W := by
    obtain ⟨i⟩ := D.exists_state
    exact (abs_nonneg _).trans (h.core i)
  have hd := D.var_nonneg t
  have ha := (show 0 ≤ D.variance t/width f t^2 by positivity).trans hr
  have hx := (show 0 ≤ 1/width f t by positivity).trans he
  apply (h.rescaled t z ((mul_le_mul_of_nonneg_right hz (by positivity)).trans hu)).trans
  unfold chargeError
  gcongr
  · exact h.volume_ratio ht
  · exact h.core_ratio ht

end Cell

end Reservoir

end Exciton
