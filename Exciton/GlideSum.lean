module

public import Exciton.GlideFibre
public import Exciton.GlideClose

/-! Finite number projection. Cancellation losses at the saddle are uniform in volume. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Glide

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

def atoms (f : ℂ → ℂ) (n : ℕ) (R x : ℝ) :=
  ∑ j : Grid n, f (x+sample R j*Complex.I)

def fit (n : ℕ) (M δ : ℝ) := (2*(n:ℝ)+1) * Real.exp (-M/12) ≤ δ

namespace Shape
variable (hf : Shape f M δ R)
include hf

theorem summed (hg : Close f g M δ R) (hn : fit n M δ)
    (hx : |x| ≤ 1/4) (ha : HasDerivAt f 0 (x:ℂ)) :
    ‖atoms g n R x / f x - totalBell n M R‖ ≤ 3080*δ*totalBell n M R := by
  have hp := hf.positive
  have hd := hf.accuracy
  rw [atoms,totalBell,sum_div,Complex.ofReal_sum,← sum_sub_distrib]
  have hu (j : Grid n) :
      ‖g (x+sample R j*Complex.I)/f x - bell M (sample R j)‖ ≤
        1026*δ*bell (M/4) (sample R j) + 2*Real.exp (-M/12) := by
    rcases le_total |sample R j| 1 with hl|hl
    · exact (hf.main_part hg hx ha hl).trans (le_add_of_nonneg_right (by positivity))
    exact (hf.other_part hg hx hl (sample_bound hf.radius j)).trans
      (le_add_of_nonneg_left (by have := bell_pos (M/4) (sample R j); positivity))
  refine (norm_sum_le ..).trans ((sum_le_sum (fun j _ => hu j)).trans ?_)
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left (halfway hp R n) hd.le
  have h₂ := mul_le_mul_of_nonneg_left (bell_one n M R) hd.le
  unfold fit at hn
  unfold totalBell at h₁ h₂
  linarith

theorem lower_sum (hn : fit n M δ)
    (hx : |x| ≤ 1/4) (ha : HasDerivAt f 0 (x:ℂ)) :
    totalBell n M R / 2 ≤ (atoms f n R x / f x).re := by
  have hh := (Complex.re_le_norm _).trans ((norm_neg _).le.trans (hf.summed hf.self hn hx ha))
  rw [neg_sub,Complex.sub_re,Complex.ofReal_re] at hh
  nlinarith [hf.small,bell_one n M R]

theorem in_phase (hn : fit n M δ)
    (hx : |x| ≤ 1/4) (ha : HasDerivAt f 0 (x:ℂ)) :
    0 < (atoms f n R x / f 0).re := by
  have hl := hf.lower_sum hn hx ha
  rw [← div_mul_div_cancel₀ (b:=f x) (hf.real_ne hx),← hf.score_real hx,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_pos (by linarith [bell_one n M R]) (hf.score_positive hx)

end Shape

end Glide

end Exciton
