module

public import Exciton.LedgeFamily

/-! Identify the small projected increment with a finite difference of the two minima. -/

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

theorem Shape.arc_base (hf : Shape f M δ R) (h₀ : 0 < f 0) (hn : 128*(1+Real.pi*R) ≤ δ*M) :
    |arcLevel R f-Real.log (area M (Real.pi*R))-hf.bottom| ≤ 4106*δ := by
  let A := area M (Real.pi*R)
  have ha : 0 < A := area_pos hf.positive hf.arc_radius
  let B := A * Real.exp hf.bottom
  have hb : 0 < B := by unfold B; positivity
  have ht : ‖arc f (Real.pi*R) 0/(B:ℂ) - 1‖ ≤ 2053*δ := by
    rw [div_sub_one (by exact_mod_cast hb.ne' : (B:ℂ) ≠ 0),norm_div,Complex.norm_real,
      Real.norm_of_nonneg hb.le,div_le_iff₀ hb]
    exact hf.arc_bottom h₀ hn hf.self hf.smooth
  have he := Knots.log_near (div_ne_zero (hf.arc_ne hn) (by exact_mod_cast hb.ne' : (B:ℂ) ≠ 0))
    (ht.trans (by linarith [hf.small]))
  have hh : |logMass (arc f (Real.pi*R) 0/(B:ℂ))| ≤ 4106*δ := he.trans (by linarith)
  rw [mass_div (hf.arc_ne hn) (by exact_mod_cast hb.ne' : (B:ℂ) ≠ 0),logMass,logMass,
    Complex.norm_real,Real.norm_of_nonneg hb.le,show B = A * Real.exp hf.bottom by rfl,Real.log_mul ha.ne' (Real.exp_pos _).ne',
    Real.log_exp,← sub_sub] at hh
  exact hh

namespace Course
variable (p : Course F M δ R r)
include p

theorem linear_move (z : ℂ) (hz : ‖z‖ ≤ 2) :
    |height (F r) z-height (F 0) z-r*(height (F 1) z-height (F 0) z)| ≤ r/10^22 := by
  obtain ⟨n,hn⟩ := p.divider
  have ht := times_bound (A:=fun t => height (F t) z) (by positivity) (p.short z hz  ·) 0 n
  rw [nsmul_eq_mul,hn,zero_add,zero_add,show (n:ℝ)^2*(r^2/10^22) = 1/10^22 by
    rw [← mul_div_assoc,← mul_pow,hn,one_pow]] at ht
  have hh := mul_le_mul_of_nonneg_left ht p.step.pos.le
  rw [← abs_of_pos p.step.pos,← abs_mul,abs_of_pos p.step.pos] at hh
  rw [mul_sub r,← mul_assoc,mul_comm r (n:ℝ),hn,one_mul] at hh
  exact hh.trans_eq (by ring)

theorem projected_move :
    |arcLevel R (F r)-arcLevel R (F 0)-r*((p.shape 1).bottom-(p.shape 0).bottom)| ≤ r/10^12 := by
  let x := (p.shape 0).center
  have hx : |x| ≤ 1/4 := (p.shape 0).central
  have ht := p.linear_move x (by rw [Complex.norm_real,Real.norm_eq_abs]; linarith)
  have hl := saddle_loss p.shape (by positivity) p.full 0
  rw [zero_add] at hl
  have hu : (p.shape 1).bottom ≤ height (F 1) x :=
    (le_add_of_nonneg_right (by have := (p.shape 1).positive; positivity)).trans ((p.shape 1).rise hx)
  have hs := (p.shape 0).arc_slope (p.shape r) p.step p.up
  have hn : (p.shape 0).bottom = height (F 0) x := rfl
  rw [hn,abs_le]
  have hp := p.step.pos
  unfold x at *
  constructor <;> linarith only [abs_le.mp ht,abs_le.mp hs,hp,
    mul_le_mul_of_nonneg_left hl hp.le,mul_le_mul_of_nonneg_left hu hp.le]


theorem projected_size :
    |arcLevel R (F r)-arcLevel R (F 0)| ≤ r/10^13+driftSize M r := by
  have ht := (p.shape 0).arc_slope (p.shape r) p.step p.up
  have hh := p.up (p.shape 0).center (by
    rw [Complex.norm_real,Real.norm_eq_abs]; linarith [(p.shape 0).central])
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp ht,abs_le.mp hh]

theorem full_pair :
    |(p.shape 1).bottom+(p.shape (-1)).bottom-2*(p.shape 0).bottom| ≤ 17/10^22 := by
  have ht := saddle_bend p.shape (by positivity) p.full 0
  rw [zero_add,zero_sub] at ht
  exact ht.trans_eq (by ring)

end Course

end Exciton.Glide
