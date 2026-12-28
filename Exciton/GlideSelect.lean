module

public import Exciton.GlideSum

/-! Quantitative ratio stability of the selected coefficient. An explicit sufficient cell count. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Glide

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

namespace Shape
variable (hf : Shape f M δ R)
include hf

theorem control (hg : Close f g M δ R) (hn : fit n M δ)
    (hx : |x| ≤ 1/4) (ha : HasDerivAt f 0 (x:ℂ)) :
    ‖atoms g n R x / atoms f n R x - 1‖ ≤ 12320*δ := by
  have hd := hf.accuracy
  have he := (hf.lower_sum hn hx ha).trans (Complex.re_le_norm _)
  have hn' : 0 < ‖atoms f n R x / f x‖ := by linarith [bell_one n M R]
  have eq : atoms g n R x / atoms f n R x =
      (atoms g n R x / f x) / (atoms f n R x / f x) := by
    simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_inv]
    have hx' := hf.real_ne hx
    field_simp
  rw [eq,div_sub_one (norm_pos_iff.mp hn'),norm_div,div_le_iff₀ hn']
  have h₁ := hf.summed hg hn hx ha
  have h₂ := hf.summed hf.self hn hx ha
  exact (norm_sub_le_norm_sub_add_norm_sub _ (totalBell n M R : ℂ) _).trans (by
    rw [norm_sub_rev (totalBell n M R : ℂ)]
    linarith [mul_le_mul_of_nonneg_left he hd.le])

theorem select (hn : fit n M δ) :
    ∃ x : ℝ, |x| < 1/4 ∧ 0 < (atoms f n R x / f 0).re ∧
      ∀ g, Close f g M δ R → ‖atoms g n R x / atoms f n R x - 1‖ ≤ 12320*δ := by
  obtain ⟨x,hx,ha⟩ := hf.saddle
  exact ⟨x,hx,hf.in_phase hn hx.le ha,fun _ hg => hf.control hg hn hx.le ha⟩

end Shape

theorem enough (n k m : ℕ) (h : n = m*k) (hδ : 0 < δ) (hp : 1 ≤ (m:ℝ))
    (hm : 576*(2*(k:ℝ)+1) ≤ δ*m) : fit n m δ := by
  have hx : (m:ℝ)/24 ≤ Real.exp (m/24) := by linarith [Real.add_one_le_exp ((m:ℝ)/24)]
  have he := pow_le_pow_left₀ (by positivity) hx 2
  rw [pow_two (Real.exp _),← Real.exp_add,show (m:ℝ)/24 + m/24 = m/12 by ring] at he
  subst n
  rw [fit,neg_div,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  push_cast
  linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_left he hδ.le]

end Glide

end Exciton
