module

public import Exciton.SpireBend

/-! One positive contribution for each retained Fourier angle, with the same normalization. -/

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

theorem Shape.arc_bottom (hf : Shape f M δ R) (h₀ : 0 < f 0)
    (hn : 128*(1+Real.pi*R) ≤ δ*M) (hg : Close f g M δ R) (hc : Differentiable ℂ g) :
    ‖arc g (Real.pi*R) 0 - ↑(area M (Real.pi*R) * Real.exp hf.bottom)‖ ≤
      2053*δ*(area M (Real.pi*R) * Real.exp hf.bottom) := by
  obtain ⟨hr,hi⟩ := hf.arc_positive (Complex.pos_iff.mp h₀).1
    (Complex.pos_iff.mp h₀).2.symm hf.central
  have he : ((f hf.center).re:ℂ) = f hf.center := Complex.ext rfl hi.symm
  have ht : ‖f hf.center‖ = (f hf.center).re := by
    conv_lhs => rw [← he,Complex.norm_real,Real.norm_of_nonneg hr.le]
  have hh := mul_le_mul_of_nonneg_right
    (hf.stationary_arc hg hc hf.central hf.derivative_zero hn) (norm_nonneg (f hf.center))
  rw [← norm_mul,sub_mul,div_mul_cancel₀ _ (hf.real_ne hf.central),ht,mul_assoc] at hh
  rw [Shape.bottom,height,Real.exp_log (norm_pos_iff.mpr (hf.real_ne hf.central)),ht,
    Complex.ofReal_mul,he]
  exact hh

variable {J : Type} [Fintype J] {F G : J → ℂ → ℂ}

theorem bottom_sum (hf : ∀ j, Shape (F j) M δ R) (h₀ : ∀ j, 0 < F j 0)
    (hn : 128*(1+Real.pi*R) ≤ δ*M) (hg : ∀ j, Close (F j) (G j) M δ R)
    (hc : ∀ j, Differentiable ℂ (G j)) :
    let S := area M (Real.pi*R) * ∑ j, Real.exp (hf j).bottom
    ‖averageArc G R - S‖ ≤ 2053*δ*S := by
  dsimp only
  rw [averageArc,mul_sum,Complex.ofReal_sum,← sum_sub_distrib,mul_sum]
  exact (norm_sum_le ..).trans (sum_le_sum fun j _ =>
    (hf j).arc_bottom (h₀ j) hn (hg j) (hc j))

end Glide

end Exciton
