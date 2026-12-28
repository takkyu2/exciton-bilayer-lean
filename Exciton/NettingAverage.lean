module

public import Exciton.ArcTogether

/-! Average an angular symbol error against a positive finite measure. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false


namespace Netting
open scoped ComplexOrder
variable {I : Type} [Fintype I] [Nonempty I]
    {f g b : I → ℂ} {ε : ℝ}

theorem norm_pos (z : ℂ) (hz : 0 < z) : ‖z‖ = z.re := by
  have hr := Complex.pos_iff.mp hz
  have he : (z.re:ℂ) = z := Complex.ext rfl hr.2
  conv_lhs => rw [← he,Complex.norm_real,Real.norm_of_nonneg hr.1.le]

theorem total_norm (hf : ∀ i, 0 < f i) : ∑ i, ‖f i‖ = ‖∑ i, f i‖ := by
  have ht : 0 < ∑ i, f i := sum_pos (fun i _ => hf i) univ_nonempty
  rw [norm_pos _ ht,Complex.re_sum]
  exact sum_congr rfl fun i _ => norm_pos _ (hf i)

def avg (f b : I → ℂ) := (∑ i, f i * b i) / ∑ i, f i

theorem average (hf : ∀ i, 0 < f i) (hb : ∀ i, ‖b i‖ = 1)
    (he : ∀ i, ‖g i / f i / b i - 1‖ ≤ ε) :
    ‖(∑ i, g i) / (∑ i, f i) - avg f b‖ ≤ ε := by
  have ht : 0 < ∑ i, f i := sum_pos (fun i _ => hf i) univ_nonempty
  rw [avg,← sub_div,norm_div,div_le_iff₀ (norm_pos_iff.mpr ht.ne'),← total_norm hf,
    ← sum_sub_distrib,mul_sum]
  refine (norm_sum_le ..).trans (sum_le_sum fun i _ => ?_)
  have hn : b i ≠ 0 := norm_ne_zero_iff.mp (ne_of_eq_of_ne (hb i) one_ne_zero)
  have hx := he i
  rw [show g i / f i / b i = g i / (f i * b i) by ring,div_sub_one (mul_ne_zero (hf i).ne' hn),norm_div,
    div_le_iff₀ (norm_pos_iff.mpr (mul_ne_zero (hf i).ne' hn)),norm_mul,hb i,mul_one] at hx
  exact hx

end Netting

end Exciton
