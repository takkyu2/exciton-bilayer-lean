module

public import Exciton.CoupledWindow

/-! A volume-independent envelope for the two-spin angular error. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Coupled

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {n k m : ℕ} {t s b c u : ℝ} {z : ℂ}

open Thermal Defect
variable {v g : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]
  {A B D H P Q V : Mat I} {r a : ℝ}

variable {κ ε : ℝ}
open Fermi

open Filter Topology
variable {c₀ c₁ d : ℝ}

def fraction (n : ℕ) (c₀ : ℝ) := 4/(c₀*Real.sqrt n)+2/n

def mist (n : ℕ) (c₀ c₁ d : ℝ) :=
  (4+c₁)*(1/n + Real.sqrt (2*fraction n c₀)) +
    4*Real.sqrt ((2 + 256/d^2)*fraction n c₀)

namespace Window
variable (w : Window n v g c₀ c₁ d)
include w

theorem loss_bound : loss n v g ≤ (2+256/d^2)*noise n g := by
  have hd := w.floor
  have hp := w.n_pos
  have hv := w.v_pos
  have hn := w.spread_pos
  have he : (n+1:ℝ)^2/v^2 ≤ 4/d^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [← mul_pow]
    have hh : (n+1:ℝ)*d ≤ 2*v := by nlinarith [w.width,w.above]
    exact (pow_le_pow_left₀ (by positivity) hh 2).trans_eq (by ring)
  have hh := mul_le_mul_of_nonneg_right he (show 0 ≤ 64*noise n g by positivity)
  unfold loss
  ring_nf at hh ⊢
  linarith

theorem small : jitter n v g (factor n v) ≤ mist n c₀ c₁ d := by
  have hn := w.n_pos
  have hp := w.c_pos
  have hk := w.zone.scale
  have hl : factor n v * n ≤ 4 := by linarith [w.zone.length]
  have he : (factor n v+g)*n ≤ 4+c₁ := by linarith [w.high]
  have hf := w.spread_pos
  have hv := w.v_pos
  have hs : noise n g / (n:ℝ)^2 ≤ fraction n c₀ := w.spread_bound
  have ht : loss n v g / (n:ℝ)^2 ≤ (2+256/d^2)*fraction n c₀ := by
    apply le_trans (div_le_div_of_nonneg_right w.loss_bound (sq_nonneg (n:ℝ)))
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  have hx : Real.sqrt (2*noise n g) / n ≤ Real.sqrt (2*fraction n c₀) := by
    have hr := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))
    rwa [← mul_div_assoc,Real.sqrt_div (by positivity),Real.sqrt_sq hn.le] at hr
  have hy : Real.sqrt (loss n v g) / n ≤ Real.sqrt ((2+256/d^2)*fraction n c₀) := by
    have hr := Real.sqrt_le_sqrt ht
    rwa [Real.sqrt_div (by unfold loss; positivity),Real.sqrt_sq hn.le] at hr
  have hg := w.g_pos
  have hz := mul_le_mul he (add_le_add (le_refl (1/(n:ℝ))) hx) (by positivity) (by positivity)
  have hr := mul_le_mul hl hy (by positivity) (by positivity)
  have ht := add_le_add hz hr
  apply le_trans _ ht
  unfold jitter err
  exact le_of_eq (by field_simp; ring)

end Window

end Coupled

end Exciton
