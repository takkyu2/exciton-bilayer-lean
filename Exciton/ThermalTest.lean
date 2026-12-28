module

public import Exciton.Vacancy
public import Exciton.Contrast

/-! Hilbert–Schmidt trial matrices for an extensive lower bound on charge fluctuations. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

variable {I : Type} [Fintype I] [DecidableEq I]
    {K A B P : Op I} {β t r α M : ℝ} {u v : I}
variable {D : Op I}

theorem contrast_trace (h : Commute D P)
    (hc : Weak.bracket D (bit u true) = bit u true) :
    (D * P * contrast P u).trace.re = overlap P u := by
  let A := bit u true
  let B := bit u false
  have ha : D * A = A * D + A := (sub_eq_iff_eq_add.mp hc).trans (add_comm ..)
  have he : D * P * (A * P * B) = P * A * (D * P * B) + P * A * P * B := by
    rw [h.eq,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc P D,ha]
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D P B,h.eq,Matrix.mul_assoc P D B]
  have hh : (P * A * P * B).trace = (P * B * P * A).trace := by
    rw [Matrix.mul_assoc (P * A),trace_mul_comm,Matrix.mul_assoc (P * B)]
  change (D * P * (A * P * B - B * P * A)).trace.re = (P * B * P * A).trace.re
  rw [Matrix.mul_sub,trace_sub,he,trace_add,hh,trace_mul_comm (P*A) (D*P*B),
    Matrix.mul_assoc (D*P) B,← Matrix.mul_assoc B P A,add_sub_cancel_left]

theorem trial_square (h : K.IsHermitian) (hd : D.IsHermitian) (β : ℝ) :
    let X := D * exp ((β/2) • K)
    (X * Xᴴ).trace.re = (exp (β • K) * D * D).trace.re := by
  let P := exp ((β/2) • K)
  have hp : Pᴴ = P := (herm_real h _).exp.eq
  change (D * P * (D * P)ᴴ).trace.re = _
  rw [conjTranspose_mul,hd.eq,hp,← Matrix.mul_assoc,Matrix.mul_assoc D P P,
    heat_square K β,Matrix.mul_assoc,trace_mul_comm]

omit [DecidableEq I] in
theorem trial_bound {X Y : Op I} (hy : Yᴴ = Y) (α : ℝ) :
    2 * (α * (X * Y).trace.re) ≤ (X * Xᴴ).trace.re + α * α * (Y * Y).trace.re := by
  have h := Board.schwarz X (α • Y)
  simpa only [Matrix.mul_smul,Matrix.smul_mul,conjTranspose_smul,star_trivial,hy,
    trace_smul,Complex.smul_re,smul_eq_mul,mul_assoc] using! h

variable {J : Type} [Fintype J]

theorem trial_upper (P : Op I) (i : J → I) (Z : ℝ)
    (hh : ∀ j, (∑ k, ‖(contrast P (i j) * contrast P (i k)).trace‖) ≤ 4096 * Z) :
    let Y := ∑ j, contrast P (i j)
    (Y * Y).trace.re ≤ Fintype.card J * (4096 * Z) := by
  dsimp only
  rw [Finset.sum_mul,trace_sum,Complex.re_sum]
  conv_rhs => rw [← card_univ,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun j _ => le_trans ?_ (hh j)
  rw [Finset.mul_sum,trace_sum,Complex.re_sum]
  exact sum_le_sum fun _ _ => Complex.re_le_norm _

theorem trial_lower (P : Op I) (i : J → I) (Z : ℝ) (hd : Commute D P)
    (hc : ∀ j, Weak.bracket D (bit (i j) true) = bit (i j) true)
    (hh : ∀ j, toll β * (Z/2) ≤ overlap P (i j)) :
    Fintype.card J * (toll β * (Z/2)) ≤ (D * P * ∑ j, contrast P (i j)).trace.re := by
  rw [Finset.mul_sum,trace_sum,Complex.re_sum]
  conv_lhs => rw [← card_univ,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun j _ => (hh j).trans_eq (contrast_trace hd (hc j)).symm

theorem fluctuation (h : K.IsHermitian) (hd : D.IsHermitian) (hc : Commute D K)
    (i : J → I) (hi : ∀ j, Weak.bracket D (bit (i j) true) = bit (i j) true)
    (hl : ∀ j, toll β * (‖partition K β‖ / 2) ≤ overlap (exp ((β/2) • K)) (i j))
    (hu : let P := exp ((β/2) • K)
          ∀ j, (∑ k, ‖(contrast P (i j) * contrast P (i k)).trace‖) ≤ 4096 * ‖partition K β‖) :
    Fintype.card J * ‖partition K β‖ * Real.exp (-(β*damping)) / 16384 ≤
      (exp (β • K) * D * D).trace.re := by
  let P := exp ((β/2) • K)
  let Y := ∑ j, contrast P (i j)
  have hy : Yᴴ = Y := by
    simp [Y,Matrix.conjTranspose_sum,contrast_adj (show P.IsHermitian from (herm_real h _).exp)]
  let a := toll β / 8192
  have ha : 0 ≤ a := div_nonneg (toll_pos β).le (by norm_num)
  have h₁ := mul_le_mul_of_nonneg_left (trial_lower P i _ (hc.smul_right _).exp_right hi hl) ha
  have h₂ := mul_le_mul_of_nonneg_left (trial_upper P i _ hu) (mul_nonneg ha ha)
  have h₃ := trial_bound (X := D*P) hy a
  have he : Real.exp (-(β*damping)) = toll β * toll β := by
    rw [toll,← Real.exp_add]
    congr 1; ring
  rw [he,← trial_square h hd β]
  dsimp only [Y,P,a] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

end Exciton.Cold
