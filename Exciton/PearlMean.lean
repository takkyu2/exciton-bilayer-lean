module

public import Exciton.NacreArc

/-! Elementary bounds for a finite average with positive real weights in complex notation. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Glide

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

open scoped ComplexOrder

variable {J : Type} [Fintype J] {W F G : J → ℂ}

def combined (W F : J → ℂ) := (∑ j, W j * F j) / ∑ j, W j

theorem combined_close (hw : ∀ j, 0 < W j) (he : ∀ j, ‖F j - G j‖ ≤ a) (ha : 0 ≤ a) :
    ‖combined W F - combined W G‖ ≤ a := by
  have h₁ (j : J) : ‖W j‖ = (W j).re := by
    obtain ⟨hh,ht⟩ := Complex.pos_iff.mp (hw j)
    have hp : ((W j).re:ℂ) = W j := Complex.ext rfl ht
    conv_lhs => rw [← hp,Complex.norm_real,Real.norm_of_nonneg hh.le]
  have hz : ∑ j, ‖W j‖ ≤ ‖∑ j, W j‖ := by
    simp only [h₁,← Complex.re_sum]
    exact Complex.re_le_norm _
  rw [combined,combined,← sub_div,norm_div,← sum_sub_distrib]
  by_cases hn : ‖∑ j, W j‖ = 0
  · rwa [hn,div_zero]
  rw [div_le_iff₀ (lt_of_le_of_ne' (norm_nonneg _) hn),mul_comm]
  apply (norm_sum_le ..).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hz ha)
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left (he j) (norm_nonneg _)

theorem combined_ratio (hw : ∀ j, W j ≠ 0) (G : J → ℂ) :
    combined W (fun j => G j/W j) = (∑ j, G j)/∑ j, W j := by
  rw [combined]
  simp only [mul_div_cancel₀ _ (hw _)]

theorem combine_norm {x y s u v : ℂ} (hs : s ≠ 0) (hv : v ≠ 0) :
    (s*x/(u*v))/(s*y/v) = x/y/u := by
  rw [mul_comm u v,div_mul_eq_div_div,div_right_comm,
    div_div_div_cancel_right₀ hv,mul_div_mul_left _ _ hs]


end Glide

end Exciton
