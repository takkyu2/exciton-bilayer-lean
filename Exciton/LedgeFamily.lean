module

public import Exciton.LedgeLogs
public import Exciton.SpireBend

/-! One analytic family for all real multiples of the chosen twist direction. -/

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

def Gentle (F : ℝ → ℂ → ℂ) (r : ℝ) :=
  ∀ z : ℂ, ‖z‖ ≤ 2 → ∀ t, |height (F (t+r)) z + height (F (t-r)) z - 2*height (F t) z| ≤
    r^2 / 10^22

theorem Gentle.neg (h : Gentle F r) : Gentle F (-r) := by
  intro z hz t
  rw [← sub_eq_add_neg,sub_neg_eq_add,add_comm,neg_sq]
  exact h _ hz _

structure Course (F : ℝ → ℂ → ℂ) (M δ R r : ℝ) : Prop where
  shape : ∀ t, Shape (F t) M δ R
  zero : ∀ t, 0 < F t 0
  small : δ ≤ 1/10^22
  step : Tight M δ R r
  short : Gentle F r
  full : Gentle F 1
  divider : ∃ n : ℕ, (n:ℝ)*r = 1

theorem gentle_move (h : ∀ t, Shape (F t) M δ R) (hd : δ ≤ 1/10^22)
    (ht : Tight M δ R r) (hv : |x| = r) (hh : Gentle F x)
    (hz : ‖z‖ ≤ 2) (t : ℝ) : |height (F (t+x)) z-height (F t) z| ≤ driftSize M r := by
  have hm := (h t).positive
  have hp := (h t).accuracy
  have hr := ht.pos
  have hx : x^2 = r^2 := by rw [← hv,sq_abs]
  have h₂ (s : ℝ) :
      |level M (F (s+x)) z+level M (F (s-x)) z-2*level M (F s) z| ≤ x^2/10^22 := by
    unfold level
    convert hh z hz s using 2
    ring
  have hs : 1 ≤ Real.sqrt M := Real.one_le_sqrt.mpr ((h t).room ht.volume)
  have ha : r/Real.sqrt M ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith [ht.unit])
  have he := increment_scaled (by positivity) ha (mul_pos hp hm).le (by positivity)
    (fun v => (h v).level_le hz) h₂ t
  rw [level,level,sub_sub_sub_cancel_right,hx,div_pow,Real.sq_sqrt hm.le,
    show 2*(δ*M)*(r^2/M) = 2*δ*r^2 by field_simp] at he
  apply le_of_mul_le_mul_left _ (by positivity : 0 < r/Real.sqrt M)
  rw [driftSize,show r/Real.sqrt M * (r/10^20*Real.sqrt M) = r^2/10^20 by field_simp]
  linarith [mul_le_mul_of_nonneg_right hd (sq_nonneg r),sq_nonneg r]

namespace Course
variable (p : Course F M δ R r)
include p

theorem up (z : ℂ) (hz : ‖z‖ ≤ 2) :
    |height (F r) z-height (F 0) z| ≤ driftSize M r := by
  simpa using gentle_move p.shape p.small p.step (abs_of_pos p.step.pos) p.short hz 0

theorem down (z : ℂ) (hz : ‖z‖ ≤ 2) :
    |height (F (-r)) z-height (F 0) z| ≤ driftSize M r := by
  simpa using gentle_move p.shape p.small p.step (by rw [abs_neg,abs_of_pos p.step.pos]) p.short.neg hz 0

theorem second :
    |arcLevel R (F r)+arcLevel R (F (-r))-2*arcLevel R (F 0)| ≤ r^2/10^12 := by
  apply (p.shape 0).arc_second (p.shape r) (p.shape (-r)) (p.zero _) (p.zero _) (p.zero _)
    p.step p.up p.down
  intro z hz
  have hh := p.short z hz 0
  rw [zero_add,zero_sub] at hh
  unfold bendSize
  linarith [sq_nonneg r]

end Course

end Exciton.Glide
