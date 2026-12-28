module

public import Exciton.TrailRows

/-! Summing the cost of a mixed change in the source and one bond. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
variable {K ρ : ι → ℝ} {ε : ℝ} {L : ℕ} {W : (Point N → ℝ) → ℝ}

namespace Trails
open Spread Knots
variable {i j o : Point N} {n k : ℕ} {e f : Edge N}
    {p : (Edge N → ℝ) → ℝ} {z u v : ℝ}

variable {G : ℂ → (Point N → ℝ) → ℝ} {c ξ η M : ℝ} {A : Edge N → ℝ}

def pull (ι : Type) [Fintype ι] (c : ℝ) := 16640*c*(volume ι)^2

def fee (c : ℝ) (i : Point N) (k : ℕ) (e : Edge N) :=
  8320*c*volume ι*fall e.1 i*(1/2:ℝ)^k

theorem fee_sum (hc : 0 ≤ c) (m : ℕ) (e : Edge N) :
    (∑ i, ∑ k ∈ range (m+1), fee c i k e) ≤ pull ι c := by
  simp only [fee,← mul_sum,← sum_mul]
  have hh := mul_le_mul (show ∑ i, fall e.1 i ≤ volume ι from geometric e.1) (half_le m)
    (by positivity) (volume_nn ι)
  have ha := volume_nn ι
  unfold pull
  convert mul_le_mul_of_nonneg_left hh (show 0 ≤ 8320*c*volume ι by positivity) using 1 <;> ring

theorem less_radius (k : ℕ) : (1/16:ℝ)^k * rise k ^ 3 ≤ 8*(1/2:ℝ)^k := by
  have hr : 1 ≤ rise k := one_le_pow₀ (by norm_num)
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (radius_price k)
  exact le_self_pow₀ (one_le_pow₀ hr) (by decide)

theorem fee_le (hc : 0 ≤ c) (i : Point N) (k : ℕ) (e : Edge N) (u : ℝ) :
    1040*(c*(1/16:ℝ)^k)*(∑ j, |chart i k (Pi.single e u) j|) ≤ fee c i k e*|u| := by
  have ha := volume_nn ι
  have hh : fall i e.1 ^ 2 ≤ fall e.1 i := by
    rw [sq,fall_rev i e.1]
    exact mul_le_of_le_one_right (fall_nn _ _) (fall_le _ _)
  have ht := mul_le_mul (less_radius k) hh (sq_nonneg _) (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_left (chart_sum i k e u) (by positivity))
  unfold fee
  convert mul_le_mul_of_nonneg_left ht
    (show 0 ≤ 1040*c*volume ι*|u| by positivity) using 1 <;> ring

end Trails

end Torus

end Exciton
