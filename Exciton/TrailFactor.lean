module

public import Exciton.TrailSize

/-! The two path sums still leave exponential decay in radius and bond separation. -/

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

theorem radius_price (k : ℕ) : (1/16:ℝ)^k * (rise k ^ 3)^2 ≤ 8*(1/2:ℝ)^k := by
  rw [rise,← pow_mul,show 3*2 = 6 by decide,pow_right_comm,pow_succ,← mul_assoc,← mul_pow,
    mul_comm]
  exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    (by positivity) (by norm_num)

theorem two_bonds (i j o : Point N) :
    (fall i j)^2 * (fall i o)^2 ≤ fall j i * fall j o := by
  rw [fall_rev i j]
  have hh := mul_le_mul_of_nonneg_left (chain j i o) (fall_nn j i)
  exact le_trans (by
    rw [show (fall j i)^2 * (fall i o)^2 = (fall j i * (fall j i * fall i o))*fall i o by ring]
    exact mul_le_of_le_one_right
      (mul_nonneg (fall_nn _ _) (mul_nonneg (fall_nn _ _) (fall_nn _ _))) (fall_le _ _)) hh

def budget (ε : ℝ) (i : Point N) (k : ℕ) (e f : Edge N) :=
  8*ε*(volume ι)^2*fall e.1 f.1 * fall e.1 i * (1/2:ℝ)^k

theorem price (he : 0 ≤ ε) (i : Point N) (k : ℕ) (e f : Edge N) (u v : ℝ) :
    ε*(1/16:ℝ)^k * (volume ι*(rise k^3*fall i e.1 ^ 2 * |u|)) *
      (volume ι*(rise k^3*fall i f.1 ^ 2 * |v|)) ≤ budget ε i k e f * |u| * |v| := by
  have ht := mul_le_mul (radius_price k) (two_bonds i e.1 f.1)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
  convert mul_le_mul_of_nonneg_right ht
    (show 0 ≤ ε*(volume ι)^2*|u| * |v| by positivity) using 1
  · ring
  unfold budget
  ring

end Trails

end Torus

end Exciton
