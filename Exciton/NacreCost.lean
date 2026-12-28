module

public import Exciton.Nacre

/-! Exponentially small ledges can be charged against the inverse cell count. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Glide

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

theorem margin (hM : 0 < M) (hb : 1 ≤ b) (hd : 0 < δ)
    (hn : 128*(1+b) ≤ δ*M) :
    (4*b+1)*Real.exp (-M/12) ≤ 64*δ/M*area M b := by
  have he : Real.exp (-M/64) / 2 =
      Real.exp (-M/12) * (Real.exp (M*(13/384))^2 / 2) := by
    rw [← mul_div_assoc,sq,← Real.exp_add,← Real.exp_add]
    congr 2
    ring
  have ha : M/32 ≤ Real.exp (M*(13/384)) := by
    linarith [Real.add_one_le_exp (M*(13/384))]
  have hs := pow_le_pow_left₀ (by positivity) ha 2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (area_lower hM hb)
    (show 0 ≤ 64*δ/M by positivity))
  rw [he,mul_left_comm,mul_comm (4*b+1)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [div_mul_eq_mul_div,le_div_iff₀ hM]
  linarith [mul_le_mul_of_nonneg_right hn hM.le,mul_le_mul_of_nonneg_left hs hd.le]

theorem mass_large (hd : δ ≤ 1/1000000) (hM : 0 < M) (hb : 1 ≤ b)
    (hn : 128*(1+b) ≤ δ*M) : 1 ≤ M := by nlinarith

theorem wide_twice (M : ℝ) (hb : 1 ≤ b) : area (M/4/4) b ≤ 4*area M b := by
  linarith [area_wide (M/4) hb,area_wide M hb]


end Glide

end Exciton
