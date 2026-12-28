module

public import Exciton.Curved

/-! In a real Gibbs state a damped mode is vacant at least half the time. A uniform lower bound on its overlap at the thermal midpoint follows. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

variable {I : Type} [Fintype I] [DecidableEq I]
    {K A B P : Op I} {β t r α M : ℝ} {u v : I}
open scoped ComplexOrder

theorem partition_pos (h : K.IsHermitian) (β : ℝ) : 0 < partition K β :=
  (exp_positive (herm_real h β)).trace_pos

theorem partition_norm (h : K.IsHermitian) (β : ℝ) :
    ‖partition K β‖ = (partition K β).re := by
  obtain ⟨hp,hz⟩ := Complex.pos_iff.mp (partition_pos h β)
  have he : ((partition K β).re:ℂ) = partition K β := by
    apply Complex.ext <;> simp [hz]
  exact (congrArg norm he.symm).trans (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp])

theorem vacancy (h : K.IsHermitian) (hb : 0 < β) (hr : 0 < r)
    (hm : Envelope K β ‖partition K β‖)
    (hd : Cost K 0 (defect K (bit u true) ↑r) (r/16)) :
    ‖partition K β‖ / 2 ≤ (exp (β • K) * bit u false * bit u true).trace.re := by
  let W := exp (β • K)
  have hD := (dissipate K (bit u true) hb.le (show 0 < (↑r:ℂ).re from hr) hd).mul
    (Cost.bit u false)
  rw [add_zero] at hD
  have hh := (Complex.re_le_norm _).trans (hD.trace hm)
  simp only [Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_smul,smul_eq_mul,
    Complex.sub_re,← Complex.ofReal_mul,← Complex.ofReal_neg,← Complex.ofReal_exp,
    Complex.re_ofReal_mul,tailFactor,Complex.ofReal_re] at hh
  have he : (bit u true * W * bit u false).trace = (W * bit u false * bit u true).trace := by
    rw [trace_mul_cycle _ _ (bit u true),Matrix.mul_assoc]
  change (W * bit u true * bit u false).trace.re - Real.exp (-(β*r)) *
    (bit u true * W * bit u false).trace.re ≤ _ at hh
  rw [he] at hh
  have hs : (W * bit u true * bit u false).trace.re + (W * bit u false * bit u true).trace.re =
      ‖partition K β‖ := by
    rw [← Complex.add_re,← trace_add,Matrix.mul_assoc,Matrix.mul_assoc,
      ← Matrix.mul_add,show bit u true * bit u false + bit u false * bit u true = 1
      from bit_unit u true,Matrix.mul_one,partition_norm h]
    rfl
  have ht := mul_nonneg (norm_nonneg (partition K β))
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hb.le hr.le))))
  change _ ≤ (W * bit u false * bit u true).trace.re
  apply le_of_mul_le_mul_left _ (show 0 < 1 + Real.exp (-(β*r)) by positivity)
  linarith

def damping : ℝ := 901/1000
def toll (β : ℝ) := Real.exp (-(β/2*damping))

theorem toll_pos (β : ℝ) : 0 < toll β := Real.exp_pos _

def overlap (P : Op I) (u : I) := (P * bit u false * P * bit u true).trace.re

theorem tilted_zero (K A B : Op I) (β α : ℝ) : tiltedPair K β α A B 0 =
    (exp (β • K) * Aᴴ * B).trace.re := by simp [tiltedPair,transport]

theorem initial_sign (h : K.IsHermitian) (hb : 0 < β)
    (hm : Envelope K β ‖partition K β‖)
    (hd : Cost K 0 (defect K (bit u true) ↑(9/10:ℝ)) (1/100000)) :
    0 ≤ tiltedPair K β damping (bit u true) (defect K (bit u true) ↑damping) 0 := by
  have hv := vacancy (u := u) h hb (by norm_num : (0:ℝ) < 9/10) hm (hd.mono (by norm_num))
  have hh := ((Cost.bit u false).prod hd).insert hm hb.le
  rw [← Matrix.mul_assoc] at hh
  have he : defect K (bit u true) ↑damping =
      defect K (bit u true) ↑(9/10:ℝ) + (1/1000:ℝ) • bit u true := by
    rw [defect,defect,add_assoc,← Complex.coe_smul,← add_smul,← Complex.ofReal_add]
    norm_num [damping]
  rw [tilted_zero,bit_adj,Bool.not_true,he,Matrix.mul_add,Matrix.mul_smul,trace_add,
    trace_smul,Complex.add_re,Complex.smul_re,smul_eq_mul]
  linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans hh)).1,norm_nonneg (partition K β)]

theorem overlap_lower (h : K.IsHermitian) (hb : 0 < β)
    (hm : Envelope K β ‖partition K β‖)
    (hd : Cost K 0 (defect K (bit u true) ↑(9/10:ℝ)) (1/100000)) :
    toll β * (‖partition K β‖ / 2) ≤ overlap (exp ((β/2) • K)) u := by
  have hv := vacancy (u := u) h hb (by norm_num : (0:ℝ) < 9/10) hm (hd.mono (by norm_num))
  have ht := tilted_grows h _ _ _ (initial_sign h hb hm hd) (by positivity : 0 ≤ β/2)
  rw [tilted_zero,bit_adj,Bool.not_true,tiltedPair,transport,bit_adj,Bool.not_true,
    show β-β/2 = β/2 by ring,Matrix.smul_mul,trace_smul,smul_eq_mul,mul_neg,neg_neg,
    ← Complex.ofReal_mul,← Complex.ofReal_exp,Complex.re_ofReal_mul] at ht
  refine (mul_le_mul_of_nonneg_left (hv.trans ht) (toll_pos β).le).trans_eq ?_
  rw [toll,← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
  rfl

end Exciton.Cold
