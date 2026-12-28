module

public import Exciton.Harmonics
public import Mathlib.Tactic.Abel

/-! Finite error estimates after isolating the constant or the two first harmonics. -/

@[expose] public section
noncomputable section
open Finset Filter Topology Real
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Complex intervalIntegral

variable {f : ℂ → ℂ} {R M x y r : ℝ}

theorem paired_tail {a : ℤ → ℂ} {w : ℂ} {q : ℝ} (h : HasSum a w)
    (hq : 0 ≤ q) (hr : q ≤ 1/2) (hm : 0 ≤ M)
    (hb : ∀ n : ℕ, ‖a ↑n‖ ≤ M*q^n ∧ ‖a (-↑n)‖ ≤ M*q^n) (k : ℕ) :
    ‖w + a 0 - ∑ i ∈ range k, (a ↑i + a (-↑i))‖ ≤ 4*M*q^k := by
  let g := fun n : ℕ => a ↑n + a (-↑n)
  have hs : HasSum (fun n => g (n+k)) (w + a 0 - ∑ i ∈ range k, g i) := by
    rw [hasSum_nat_add_iff,sub_add_cancel]
    exact h.nat_add_neg
  have hg := (hasSum_geometric_of_lt_one hq (hr.trans_lt (by norm_num))).mul_left (2*M*q^k)
  refine (hs.norm_le_of_bounded hg ?_).trans ?_
  · intro n
    apply (norm_add_le ..).trans
    have h' := add_le_add (hb (n+k)).1 (hb (n+k)).2
    refine h'.trans_eq ?_
    rw [pow_add]
    ring
  have he : (1-q)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-q)]
    linarith
  exact (mul_le_mul_of_nonneg_left he (show 0 ≤ 2*M*q^k by positivity)).trans_eq (by ring)

theorem Band.tail (hf : Band f R M) {z : ℂ} (hz : |z.re| ≤ r) (hr : r+1 ≤ R) (k : ℕ) :
    ‖f z + cyl f 0 0 - ∑ i ∈ range k,
      (cyl f 0 ↑i * cexp (↑i * z) + cyl f 0 (-↑i) * cexp (-↑i * z))‖ ≤
      4*M*Real.exp (r-R)^k := by
  have h := hf.fourier_sum hz hr z.im
  rw [line_eta] at h
  have hR : |z.re| ≤ R := by linarith
  have h₀ : |(0:ℝ)| ≤ R := by rw [abs_zero]; linarith [abs_nonneg z.re]
  have ht (n : ℤ) : term f z.re z.im n = cyl f 0 n * cexp (↑n * z) := by
    rw [term,hf.cyl_move hR h₀,ofReal_zero,sub_zero,mul_comm _ (cyl _ _ _),
      mul_assoc,← Complex.exp_add,← mul_add,Complex.re_add_im]
  have hh := paired_tail (M := M) h (Real.exp_pos _).le (exp_smaller hr)
    ((norm_nonneg _).trans (hf.bound z hR)) (fun n => by
      rw [term_norm,term_norm]
      exact hf.geometric hz (by linarith) n) k
  simpa only [ht,Int.cast_zero,zero_mul,Complex.exp_zero,mul_one,Int.cast_natCast,
    Int.cast_neg] using hh

theorem Band.central (hf : Band f R M) {z : ℂ} (hz : |z.re| ≤ r) (hr : r+1 ≤ R) :
    ‖f z - cyl f 0 0‖ ≤ 4*M*Real.exp (r-R) := by
  have ht := hf.tail hz hr 1
  simp only [Finset.sum_range_one,Nat.cast_zero,neg_zero,zero_mul,
    Complex.exp_zero,mul_one,pow_one] at ht
  convert ht using 2
  abel

theorem Band.first (hf : Band f R M) {z : ℂ} (hz : |z.re| ≤ r) (hr : r+1 ≤ R)
    (h : cyl f 0 0 = 0) :
    ‖f z - (cyl f 0 1 * cexp z + cyl f 0 (-1) * cexp (-z))‖ ≤
      4*M*Real.exp (r-R)^2 := by
  simpa [sum_range_succ,h] using hf.tail hz hr 2

end Exciton.Cold
