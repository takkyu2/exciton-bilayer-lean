module

public import Exciton.Model

/-! Multiplicative comparison with a complex Gaussian, uniform in the volume. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Glide

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

def gauss (M : ℝ) (z : ℂ) := Complex.exp (M*z^2/4)

def band (f : ℂ → ℂ) (M δ : ℝ) :=
  ∀ z : ℂ, ‖z‖ ≤ 2 →
    Real.exp (-(δ*M)) ≤ ‖f z / gauss M z‖ ∧ ‖f z / gauss M z‖ ≤ Real.exp (δ*M)

theorem small_law (ha : 0 ≤ a) (hs : a ≤ 1/2) :
    Real.exp (-(2*a)) ≤ 1-a ∧ 1+a ≤ Real.exp (2*a) := by
  constructor
  · rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*a))
      (by linarith : 0 ≤ 1-a)]
  linarith [Real.add_one_le_exp (2*a)]

theorem powers (ha : 0 ≤ a) (hs : a ≤ 1/2) (hl : (1-a)^m ≤ ‖w‖)
    (hu : ‖w‖ ≤ (1+a)^m) :
    Real.exp (-(2*a*m)) ≤ ‖w‖ ∧ ‖w‖ ≤ Real.exp (2*a*m) := by
  rw [← neg_mul,mul_comm _ (m:ℝ),mul_comm (2*a),Real.exp_nat_mul,Real.exp_nat_mul]
  exact ⟨(pow_le_pow_left₀ (Real.exp_pos _).le (small_law ha hs).1 _).trans hl,
    hu.trans (pow_le_pow_left₀ (by positivity) (small_law ha hs).2 _)⟩

theorem compare_gauss {p q : ℂ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (h₀ : ‖p / Complex.exp (z^2/4) - 1‖ ≤ a)
    (hl : (1-b)^m ≤ ‖q‖) (hu : ‖q‖ ≤ (1+b)^m) (hδ : 2*a+2*b ≤ δ) :
    Real.exp (-(δ*m)) ≤ ‖q * p^m / gauss m z‖ ∧
      ‖q * p^m / gauss m z‖ ≤ Real.exp (δ*m) := by
  let t := p / Complex.exp (z^2/4)
  have ht : ‖t - 1‖ ≤ a := h₀
  have hp : 1-a ≤ ‖t‖ ∧ ‖t‖ ≤ 1+a := by
    have hh := norm_sub_norm_le t 1
    have he := norm_sub_norm_le (1:ℂ) t
    rw [norm_sub_rev] at he
    rw [norm_one] at hh he
    constructor <;> linarith
  have hq := powers hb hb' hl hu
  have hh := powers (m:=m) (w:=t^m) ha ha'
    (by rw [norm_pow]; exact pow_le_pow_left₀ (by linarith) hp.1 _)
    (by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hp.2 _)
  have he : gauss m z = Complex.exp (z^2/4)^m := by
    rw [gauss,← Complex.exp_nat_mul,Complex.ofReal_natCast,mul_div_assoc]
  rw [he,mul_div_assoc,← div_pow,norm_mul]
  have hd := mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α:=ℝ) m)
  constructor
  · refine le_trans ?_ (mul_le_mul hq.1 hh.1 (Real.exp_pos _).le (norm_nonneg _))
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith
  refine le_trans (mul_le_mul hq.2 hh.2 (norm_nonneg _) (Real.exp_pos _).le) ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

end Glide

end Exciton
