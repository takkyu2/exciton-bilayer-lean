module

public import Exciton.ThawRead

/-! The elementary cosine expansion keeps an explicit uniform cubic remainder. -/

@[expose] public section
noncomputable section
open Finset
open scoped ComplexConjugate ComplexOrder
namespace Exciton.Glide
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

open Real
variable {S C e v l t p q s d : ℝ}

theorem third_sin (hx : |x| ≤ 1) : |sin x - x| ≤ |x|^3 := by
  have hh := Real.sin_bound hx
  have hu : |x|^5 ≤ |x|^3 := pow_le_pow_of_le_one (abs_nonneg _) hx (by decide)
  have he : |x^3| = |x|^3 := abs_pow x 3
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hh,(abs_le.mp he.le),pow_nonneg (abs_nonneg x) 3]

theorem third_cos (hx : |x| ≤ 1) : |cos x - (1-x^2/2)| ≤ |x|^3 := by
  have hh := Real.cos_bound hx
  have hu : |x|^4 ≤ |x|^3 := pow_le_pow_of_le_one (abs_nonneg _) hx (by decide)
  linarith [pow_nonneg (abs_nonneg x) 3]

theorem cos_local (x : ℝ) (hv : |v| ≤ 1/10^12) (ht : |t| ≤ 1) :
    |cos (x-t*v)-cos x-t*(sin x*v)-t^2*(-cos x*v^2/2)| ≤ t^2*v^2/10^10 := by
  have h₁ : |t*v| ≤ 1/10^12 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans hv
  have h₂ : |t*v| ≤ 1 := by linarith
  have h₃ : |t*v|^3 ≤ t^2*v^2/10^12 := by
    rw [pow_succ,sq_abs,mul_pow]
    linarith [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ t^2*v^2)]
  have h₄ : ∀ a b : ℝ, |a| ≤ 1 → |b| ≤ |t*v|^3 → |a*b| ≤ |t*v|^3 := by
    intro a b ha hb
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hb
  rw [cos_sub,show cos x*cos (t*v)+sin x*sin (t*v)-cos x-t*(sin x*v)-t^2*(-cos x*v^2/2) =
    cos x*(cos (t*v)-(1-(t*v)^2/2)) + sin x*(sin (t*v)-t*v) by ring]
  apply (abs_add_le ..).trans
  exact (add_le_add (h₄ _ _ (abs_cos_le_one x) (third_cos h₂))
    (h₄ _ _ (abs_sin_le_one x) (third_sin h₂))).trans (by linarith [pow_nonneg (abs_nonneg (t*v)) 3])

end Exciton.Glide
