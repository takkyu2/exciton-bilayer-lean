module

public import Exciton.MeltTail

/-! Simultaneous analytic and finite-difference radii for a fixed choice of microscopic couplings. -/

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

variable {V : ℝ}
structure StepRange (M V r : ℝ) : Prop where
  pos : 0 < r
  small : r ≤ 1/1000
  sqrt : r*Real.sqrt M ≤ 1
  spin : r*(M*M) ≤ 1/10^5
  inside : r*V < 1/M^3
  price : 12*(M^3)^3*(r*V) ≤ 1/(4000*V^2)

theorem has_step (hm : 100000 ≤ M) (hv : 0 < V) (hl : V ≤ M^2) :
    StepRange M V (tinyStep M) := by
  have hp : 0 < M := by linarith
  have h₁ : 1 ≤ M := by linarith
  have h₂ (n : ℕ) (hn : 1 ≤ n) : 100000 ≤ M^n :=
    hm.trans (by simpa using pow_le_pow_right₀ h₁ hn)
  have hh : tinyStep M*(M*M) ≤ 1/10^5 := by
    unfold tinyStep
    field_simp
    linarith only [h₂ 18 (by decide)]
  refine ⟨by unfold tinyStep; positivity,?_,?_,hh,?_,?_⟩
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith [h₂ 20 (by decide)])
  · have hs : Real.sqrt M ≤ M := Real.sqrt_le_iff.mpr ⟨hp.le,le_self_pow₀ h₁ (by decide)⟩
    exact (mul_le_mul_of_nonneg_left (hs.trans (le_mul_of_one_le_right hp.le h₁))
      (by unfold tinyStep; positivity : 0 ≤ tinyStep M)).trans (hh.trans (by norm_num))
  · apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hl (by unfold tinyStep; positivity : 0 ≤ tinyStep M))
    unfold tinyStep; field_simp
    linarith only [h₂ 15 (by decide)]
  rw [le_div_iff₀ (by positivity)]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl
    (by unfold tinyStep; positivity : 0 ≤ tinyStep M)) (by positivity))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv.le hl 2) (by norm_num : (0:ℝ) ≤ 4000))
    (by positivity) (by unfold tinyStep; positivity))
  unfold tinyStep; field_simp
  linarith only [h₂ 5 (by decide)]

end Exciton.Glide
