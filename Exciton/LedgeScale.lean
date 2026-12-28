module

public import Exciton.LedgeSecond
public import Exciton.EchoSchwarz

/-! Budgets for a small real step in the twist at fixed temperature. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate ComplexOrder
namespace Exciton.Glide
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

def driftSize (M r : ℝ) := (r/10^20)*Real.sqrt M
def bendSize (r : ℝ) := r^2/10^20

structure Tight (M δ R r : ℝ) : Prop where
  volume : 128*(1+Real.pi*R) ≤ δ*M
  tail : (4*(Real.pi*R)+1)*Real.exp (-M/12) ≤ bendSize r*area M (Real.pi*R)
  pos : 0 < r
  unit : r ≤ 1
  little : r*Real.sqrt M ≤ 1

namespace Tight
variable (t : Tight M δ R r)
include t

theorem drift_pos (hm : 0 < M) : 0 < driftSize M r := by
  have := t.pos
  unfold driftSize
  positivity

theorem drift_small : driftSize M r ≤ 1/100 := by
  unfold driftSize
  linarith [t.little]

theorem bend_pos : 0 < bendSize r := by
  have := t.pos
  unfold bendSize
  positivity

theorem bend_small : bendSize r ≤ 1/100 := by
  unfold bendSize
  nlinarith [t.unit,t.pos]

theorem first_price (hm : 0 < M) :
    2*(4*(512*driftSize M r/Real.sqrt M)+3*bendSize r) ≤ r/10^15 := by
  rw [driftSize,← mul_assoc,mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hm).ne',bendSize]
  nlinarith [t.pos,t.unit]

theorem second_price (hm : 0 < M) :
    2*(4*(68*bendSize r+65536*(driftSize M r)^2/M)+9*bendSize r) +
      (2*(4*(512*driftSize M r/Real.sqrt M)+3*bendSize r))^2 ≤ r^2/10^13 := by
  have ha := pow_le_pow_left₀ (by have := t.bend_pos; have := t.drift_pos hm; positivity)
    (t.first_price hm) 2
  apply (add_le_add_right ha _).trans
  rw [driftSize,mul_pow,Real.sq_sqrt hm.le,← mul_assoc,mul_div_cancel_right₀ _ hm.ne',bendSize]
  nlinarith [sq_nonneg r]

end Tight

end Exciton.Glide
