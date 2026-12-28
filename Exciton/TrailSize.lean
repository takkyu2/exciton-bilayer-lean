module

public import Exciton.TrailRead
public import Exciton.TrailGeo

/-! Summing responses of all endpoints to one bond. -/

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

def rise (k : ℕ) := (4/3:ℝ)^(k+1)

theorem rise_nn (k : ℕ) : 0 ≤ rise k := by unfold rise; positivity

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem pay (hd : distance i j ≤ k+1) : 1 ≤ rise k * fall i j := by
  rw [fall,rise]
  have ht := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num) hd
  exact le_trans (by rw [← mul_pow]; norm_num)
    (mul_le_mul_of_nonneg_left ht (show 0 ≤ (4/3:ℝ)^(k+1) by positivity))

theorem chart_point (i : Point N) (k : ℕ) (e : Edge N) (u : ℝ) (j : Point N) :
    |chart i k (Pi.single e u) j| ≤
      fall i j * (rise k ^ 3 * fall i e.1 ^ 2 * |u|) := by
  rcases chart_step i k e u j with h|⟨hd,hf,h⟩
  · rw [h,abs_zero]
    exact mul_nonneg (fall_nn _ _)
      (mul_nonneg (mul_nonneg (pow_nonneg (rise_nn _) _) (sq_nonneg _)) (abs_nonneg _))
  have ha : |chart i k (Pi.single e u) j| = |u| := by rcases h with h|h <;> simp [h]
  rw [ha]
  have hh := mul_nonneg (show 0 ≤ rise k by exact rise_nn _) (fall_nn i j)
  refine le_trans ?_ (le_of_eq (show rise k * fall i j * (rise k * fall i e.1)^2 * |u| =
    _ by ring))
  exact le_mul_of_one_le_left (abs_nonneg _)
    (one_le_mul_of_one_le_of_one_le (pay hd) (one_le_pow₀ (pay hf)))

theorem chart_sum (i : Point N) (k : ℕ) (e : Edge N) (u : ℝ) :
    ∑ j, |chart i k (Pi.single e u) j| ≤
      volume ι * (rise k ^ 3 * fall i e.1 ^ 2 * |u|) := by
  have hh := sum_le_sum (s:=univ) fun j _ => chart_point i k e u j
  rw [← sum_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (geometric i)
    (mul_nonneg (mul_nonneg (pow_nonneg (rise_nn _) _) (sq_nonneg _)) (abs_nonneg _)))

end Trails

end Torus

end Exciton
