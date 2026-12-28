module

public import Exciton.FlintCost

/-! Dual weighted covariance for a pair of real observations after an arbitrary frame. -/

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

variable {k : E → ℝ} {b' : E → E}

variable [FiniteDimensional ℝ E]

theorem Tray.two_rates (e : Tray l f g H D) (hs : Safe W 0 l (1/16))
    (hc : 0 < c) (hK : 0 < K) (hm : ∀ y z, dot (W y) (M z) = dot y z)
    (he : ∀ x y, ‖W (H x y)‖ ≤ 1/12000*‖W y‖)
    (hr : Traced r b) (hb : ∀ x, ‖W (b x)‖ ≤ 1/12000*c)
    (hh : Traced h b') (ht : ∀ x, ‖M (b' x)‖ ≤ 1/12000*K) (x : E) :
    |examine l f (fun z => r z*h z) x - examine l f r x*examine l f h x| ≤ c*K := by
  have h₁ (t : ℝ) (h : |t| * K = c) (z y : E) :
      |dot y (t • b' z)| ≤ c/12000*‖W y‖ := by
    rw [map_smul,smul_eq_mul,abs_mul,← hm]
    apply (mul_le_mul_of_nonneg_left ((dot_abs ..).trans
      (mul_le_mul_of_nonneg_left (ht z) (norm_nonneg _))) (abs_nonneg t)).trans
    rw [← h]
    exact le_of_eq (by ring)
  let φ := survey l f x
  have h₀ : Mean φ := e.mean x
  have h₂ (t : ℝ) (ht : |t| * K = c) :
      t*(φ (fun z => r z*h z) - φ r*φ h) ≤ (1/16)^2*c^2 := by
    have hv := e.corner_cost hs hc.le he hr hb (hh.scale t) (h₁ t ht) x
    have he : (fun z => r z*(t*h z)) = fun z => t*(r z*h z) := funext fun z => mul_left_comm ..
    change φ (fun z => r z*(t*h z)) - φ r*φ (fun z => t*h z) ≤ _ at hv
    rw [he,h₀.scale t (hr.val.prod hh.val),h₀.scale t hh.val] at hv
    linarith only [hv]
  change |φ (fun z => r z*h z) - φ r * φ h| ≤ c*K
  apply le_of_mul_le_mul_left _ (div_pos hc hK)
  have hz : |c/K| * K = c := by rw [abs_of_pos (div_pos hc hK),div_mul_cancel₀ _ hK.ne']
  rw [show c/K*(c*K) = c^2 by field_simp,← abs_of_pos (div_pos hc hK),← abs_mul]
  exact (abs_le.mpr ⟨by linarith only [h₂ (-(c/K)) (by rw [abs_neg,hz])],h₂ _ hz⟩).trans
    (by linarith only [sq_nonneg c])

end Exciton.Glaze
