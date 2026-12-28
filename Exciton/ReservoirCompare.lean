module

public import Exciton.ReservoirApprox
public import Exciton.ReservoirScore

/-! The two large spins and the bounded components contribute different errors on the central disk. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Reservoir

open Filter Topology
variable {t u r s b c B a F L H K ε : ℝ} {n m k : ℕ} {z w : ℂ}

namespace Data
variable (D : Data)

theorem core_cost (h : D.Bounded r) (t : ℝ) (z : ℂ) :
    Tracks (D.centeredExp t z) 1 (r^2*‖z‖^2)
      (3*Real.exp (‖z‖*(2*r))*‖z‖^2*D.variance t) := by
  have hv := D.var_nonneg t
  have hx : 1 ≤ Real.exp (r^2*‖z‖^2) := Real.one_le_exp_iff.mpr (by positivity)
  refine ⟨(D.limit_complex h t z).trans ?_,(norm_one (α:=ℂ)).le.trans hx,
    (D.quadratic h t z).trans (le_mul_of_one_le_left (by positivity) hx)⟩
  rw [Real.exp_le_exp,← sq_abs z.re]
  gcongr
  exact Complex.abs_re_le_norm _

end Data
variable {T : Type} [Fintype T] {f : T → Data} {q : T → ℝ}
  {D : Data} {V ω δ η W : ℝ}

theorem Bank.number (h : Bank f q b L) : (Fintype.card T:ℝ) ≤ population q := by
  simpa [population] using sum_le_sum (s:=univ) fun i _ => (h.blocks i).count

theorem Bank.bath_cost (h : Bank f q b L) (hl : 0 ≤ L) (t : ℝ) (hz : ‖z‖*(2*L) ≤ 1) :
    Tracks (∏ i, (f i).centeredExp t z) (Data.gauss (bulkVar f t) z)
      (Fintype.card T * (L^2*‖z‖^2)) (3*‖z‖^3*L*bulkVar f t) := by
  have hp (i : T) : (f i).Bounded L := fun j =>
    ((h.blocks i).magnet j).trans (by linarith [h.bounded i])
  have hh := Tracks.prod univ (fun i _ => (f i).tracks (hp i) hl t hz)
  simp only [Data.gauss,← Complex.exp_sum,← Finset.sum_div,← Finset.mul_sum,
    ← Complex.ofReal_sum,sum_const,card_univ,nsmul_eq_mul] at hh
  rw [mul_left_comm (Fintype.card T:ℝ)]
  exact hh

namespace Cell
variable (h : Cell D f q b B W V ω K L)
include h

theorem bulk_upper (t : ℝ) : bulkVar f t ≤ L*V :=
  (h.bath.fluctuations h.upper (le_refl |t|)).2.trans
    (mul_le_mul_of_nonneg_left h.total h.L_pos.le)

theorem approximation (t : ℝ) (hz : ‖z‖*(2*L) ≤ 1) :
    ‖transform D f t z - Data.gauss (bulkVar f t) z‖ ≤
    Real.exp ((K+L^2)*(V*‖z‖^2)) *
      (3*Real.exp (‖z‖*(2*W))*‖z‖^2*D.variance t + 3*‖z‖^3*L*bulkVar f t) := by
  have ht := ((D.core_cost h.core t z).mul (h.bath.bath_cost h.L_pos.le t hz)).cost
  rw [one_mul] at ht
  apply ht.trans
  have hp := h.L_pos
  have hc := D.var_nonneg t
  have hv := h.positive t
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right h.compare (sq_nonneg ‖z‖),
    mul_le_mul_of_nonneg_right (h.bath.number.trans h.total)
      (show 0 ≤ L^2*‖z‖^2 by positivity)]

end Cell

end Reservoir

end Exciton
