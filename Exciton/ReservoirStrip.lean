module

public import Exciton.ReservoirGeometry
public import Exciton.ReservoirShift

/-! A Gaussian modulus bound on the full Fourier period of a cell, including a complex shift. -/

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

def transform (D : Data) (f : T → Data) (t : ℝ) (z : ℂ) :=
  D.centeredExp t z * ∏ i, (f i).centeredExp t z

theorem transform_zero (D : Data) (f : T → Data) (t : ℝ) : transform D f t 0 = 1 := by
  simp [transform,Data.centered_zero]

theorem transform_diff (D : Data) (f : T → Data) (t : ℝ) :
    Differentiable ℂ (transform D f t) := by
  unfold transform
  apply Differentiable.mul (D.centered_diff _)
  exact Differentiable.fun_finsetProd (fun i _ => (f i).centered_diff _)

theorem Bank.factor_bound (h : Bank f q b L) (hb : b ≤ B) (ht : |t+z.re| ≤ H)
    (hz : |z.im| ≤ Real.pi) :
    ‖∏ i, (f i).centeredExp t z‖ ≤
      Real.exp (L*population q*z.re^2 - Fintype.card T * (seed L B H ^2*z.im^2/16)) := by
  have he (i : T) : ‖(f i).centeredExp t z‖ ≤
      Real.exp (L*q i*z.re^2 - seed L B H ^2*z.im^2/16) := by
    have hp := (h.blocks i).pos
    apply ((f i).suppression (h.blocks i).magnet (seed_pos ..).le
      ((h.blocks i).adjacent (h.bounded i) hb ht) hz).trans
    rw [Real.exp_le_exp]
    exact sub_le_sub (mul_le_mul_of_nonneg_right (by nlinarith [h.bounded i])
      (sq_nonneg z.re)) le_rfl
  rw [norm_prod]
  apply (prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => he i)).trans_eq
  rw [← Real.exp_sum,sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,sum_const,
    nsmul_eq_mul,card_univ,population]

def penalty (L B H : ℝ) := seed L B H ^2/(32*L)

theorem penalty_pos (hl : 0 < L) (B H : ℝ) : 0 < penalty L B H :=
  div_pos (pow_pos (seed_pos ..) _) (by positivity)

namespace Cell
variable (h : Cell D f q b B W V ω K L)
include h

theorem gaussian_cap (ht : |t+z.re| ≤ H) (hz : |z.im| ≤ Real.pi) :
    ‖transform D f t z‖ ≤ Real.exp (V*((K+L)*z.re^2-penalty L B H*z.im^2)) := by
  rw [transform,norm_mul]
  apply le_trans (mul_le_mul (D.limit_complex h.core _ _)
    (h.bath.factor_bound h.upper ht hz) (norm_nonneg _) (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.exp_le_exp,penalty]
  have hp := h.L_pos
  have hh := mul_le_mul_of_nonneg_right (add_le_add h.compare
    (mul_le_mul_of_nonneg_left h.total hp.le)) (sq_nonneg z.re)
  have he : V*(seed L B H^2/(32*L)*z.im^2) ≤
      Fintype.card T * (seed L B H^2*z.im^2/16) := by
    rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right h.many (show 0 ≤ seed L B H^2*z.im^2 by positivity)]
  linarith

end Cell

end Reservoir

end Exciton
