module

public import Exciton.LedgeSlope

/-! Only the value at zero, one first difference and one symmetric difference enter the stiffness comparison. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate ComplexOrder
namespace Exciton.Glide
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

variable {F : ℝ → ℂ → ℂ} {B : ℝ → ℝ}

def arcFee (M R : ℝ) (F : ℝ → ℂ → ℂ) (x : ℝ) :=
  arcLevel R (F x)-Real.log (area M (Real.pi*R))

structure Reading (J B : ℝ → ℝ) (r : ℝ) : Prop where
  origin : |J 0-B 0| ≤ 1/10^10
  small : |J r-J 0| ≤ 1/10^10
  match_up : |J r-J 0-r*(B 1-B 0)| ≤ r/10^10
  second : |J r+J (-r)-2*J 0| ≤ r^2/10^10
  wide : |B 1+B (-1)-2*B 0| ≤ 1/10^10

theorem Course.reading (p : Course F M δ R r)
    (hb : ∀ t, |B t-(p.shape t).bottom| ≤ 1/10^20) : Reading (arcFee M R F) B r := by
  have hp := p.step.pos
  have h₀ := abs_le.mp (hb 0)
  have h₁ := abs_le.mp (hb 1)
  have h₂ := abs_le.mp (hb (-1))
  constructor
  · have ht := (p.shape 0).arc_base (p.zero _) p.step.volume
    rw [arcFee,abs_le]
    constructor <;> linarith only [abs_le.mp ht,p.small,h₀]
  · rw [arcFee,arcFee,sub_sub_sub_cancel_right]
    refine p.projected_size.trans ?_
    unfold driftSize
    linarith only [p.step.unit,p.step.little]
  · rw [arcFee,arcFee,sub_sub_sub_cancel_right,abs_le]
    constructor <;> linarith only [abs_le.mp p.projected_move,hp,
      mul_le_mul_of_nonneg_left h₀.1 hp.le,mul_le_mul_of_nonneg_left h₀.2 hp.le,
      mul_le_mul_of_nonneg_left h₁.1 hp.le,mul_le_mul_of_nonneg_left h₁.2 hp.le]
  · unfold arcFee
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp p.second,sq_nonneg r]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp p.full_pair,h₀,h₁,h₂]

end Exciton.Glide
