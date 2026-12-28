module

public import Exciton.AvensRows

/-! Global comparison with the cosine cost at zero twist for arbitrary rough configurations. -/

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

variable {J : (Edge N → ℝ) → ℝ} {m : ℝ}

def circleCost (t : Point N → ℝ) := ∑ e, (1 - Real.cos (slope t e))

theorem circle_nn (t : Point N → ℝ) : 0 ≤ circleCost t :=
  sum_nonneg fun _ _ => sub_nonneg.mpr (Real.cos_le_one _)

theorem SymmetricExtension.chord (h : SymmetricExtension ε W J)
    (hd : Fintype.card ι ≤ 3) (hp : 0 ≤ ε) (u : Edge N → ℝ) :
    |J u - J 0| ≤ 4128*ε * ∑ e, (1-Real.cos (u e)) :=
  (h.regular.chord h.even h.shift (by positivity : 0 ≤ 1032*ε)
    (edgeCost_nn hp) (edgeCost_rows hd hp) (edgeCost_cols hd hp) u).trans_eq (by ring)

theorem angular_chord (h : BondLocal ε W) (he : ∀ t, W (-t) = W t)
    (hd : Fintype.card ι ≤ 3) (hp : 0 ≤ ε) (t : Point N → ℝ) :
    |W t - W 0| ≤ 4128*ε * circleCost t := by
  obtain ⟨J,hJ⟩ := even_extension h he
  have hh := hJ.chord hd hp (slope t)
  rw [hJ.on_slope,← show slope (0 : Point N → ℝ) = 0 by funext; simp [slope],
    hJ.on_slope] at hh
  exact hh

omit [∀ i, NeZero (P i)] in
theorem circle_lower (P : ι → ℕ) (hK : ∀ i, m ≤ K i) (t : Point N → ℝ) :
    m * circleCost t ≤ spinCost P K 0 t := by
  rw [circleCost,Fintype.sum_prod_type,mul_sum,spinCost]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  simp only [slope,Pi.zero_apply,mul_zero,sub_zero]
  exact mul_le_mul_of_nonneg_right (hK a) (sub_nonneg.mpr (Real.cos_le_one _))

omit [∀ i, NeZero (P i)] in
theorem circle_upper (P : ι → ℕ) (hK : ∀ i, K i ≤ m) (t : Point N → ℝ) :
    spinCost P K 0 t ≤ m * circleCost t := by
  rw [circleCost,Fintype.sum_prod_type,mul_sum,spinCost]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun a _ => ?_
  simp only [slope,Pi.zero_apply,mul_zero,sub_zero]
  exact mul_le_mul_of_nonneg_right (hK a) (sub_nonneg.mpr (Real.cos_le_one _))

end Trails


end Torus

end Exciton
