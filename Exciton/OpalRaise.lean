module

public import Exciton.OpalEstimate

/-! An absolute and a relative comparison with the same error budget. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {r h : E → ℝ} {b : E → E} {l m : List E}

variable {φ : (E → ℝ) → ℝ} {U V T : E → ℂ} {q q' : ℂ}
open scoped ComplexConjugate

variable {P : E → ℂ} {α β γ ε τ η κ δ : ℝ}

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem ratio_scalar (hn : 0 ≤ η) (ht : η ≤ 1/1000) (hk : 0 ≤ K) (hh : 0 ≤ d)
    (hq : ‖q‖ = ‖q‖*d)
    (hb : ‖q'-q‖ ≤ K*(1+18*η)*d + 25*η*‖q'‖) :
    ‖q'-q‖ ≤ ((1+64*η)*K+64*η*‖q‖)*d := by
  have h₁ : ‖q'‖ ≤ ‖q'-q‖+‖q‖ := by simpa using norm_add_le (q'-q) q
  have ha : 0 < 1-25*η := by linarith only [ht]
  apply le_of_mul_le_mul_left _ ha
  have h₂ := mul_le_mul_of_nonneg_right ht (show 0 ≤ η*K*d by positivity)
  have h₃ := mul_le_mul_of_nonneg_right ht (show 0 ≤ η*‖q‖*d by positivity)
  linarith only [hb,h₂,h₃,congrArg (fun t => η*t) hq,mul_le_mul_of_nonneg_left h₁ hn,
    show 0 ≤ η*K*d by positivity,show 0 ≤ η*‖q‖*d by positivity]

structure Comparison (W : E →ₗ[ℝ] E) (P U V : E → ℂ) (h : E → ℝ) (α τ η K : ℝ)
    (q : ℂ) : Prop where
  signal : Relative W P U V α τ η
  real : Gentle W h α η
  nn : 0 ≤ K
  which : q = 0 ∨ h = fun _ => 1
  bound : ∀ x, ‖residual U V q x‖ ≤ K*h x*‖U x‖

def raise (η K : ℝ) (q : ℂ) := (1+64*η)*K+64*η*‖q‖

theorem raise_budget (hn : 0 ≤ η) (ht : η ≤ 1/1000) (hk : 0 ≤ K) (q : ℂ) :
    raise η K q + 1000*(4/5*η)*(raise η K q+‖q‖) ≤ K+1000*η*(K+‖q‖) := by
  unfold raise
  have he := mul_le_mul_of_nonneg_right ht (show 0 ≤ η*(K+‖q‖) by positivity)
  linarith only [he,show 0 ≤ η*(K+‖q‖) by positivity]

end Exciton.Glaze
