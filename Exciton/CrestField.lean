module

public import Exciton.CrestLift
public import Exciton.CrestCost

/-! Regularity of the lifted field in the real source. -/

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

theorem sum_control (N : ι → ℕ) [∀ i, NeZero (N i)] (m : ℕ)
    (B : Point N → ℕ → ℝ) (hc : 0 ≤ c)
    (hb : ∀ i k, |B i k| ≤ c*(1/16:ℝ)^k) :
    |∑ i, ∑ k ∈ range (m+1), B i k| ≤ Fintype.card (Point N) * (c*2) := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun i _ => (abs_sum_le_sum_abs ..).trans ?_
  apply le_trans (sum_le_sum fun k _ => hb i k)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((sum_le_sum (s:=range (m+1)) fun k _ =>
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num : (1/16:ℝ) ≤ 1/2) k).trans
      (half_le m)) hc

def FullRound (G : ℂ → (Point N → ℝ) → ℝ) (c : ℝ) :=
  ∀ i k, Round G distance i (pre (Point N) i) k (c*(1/16:ℝ)^k)

namespace FullRound
variable (h : FullRound G c)
include h

theorem varying (hc : 0 ≤ c) (A : Edge N → ℝ) :
    ContinuousOn (fun x => ∑ i, ∑ k ∈ range (last N+1), portion G x i k A) zone := by
  let L : NNReal := ⟨Fintype.card (Point N) * (8*c*2),by positivity⟩
  suffices LipschitzOnWith L
      (fun x => ∑ i, ∑ k ∈ range (last N+1), portion G x i k A) zone from
    this.continuousOn
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro y hy x hx
  simp only [Real.dist_eq,← sum_sub_distrib]
  have ha (i : Point N) (k : ℕ) :
      |portion G y i k A - portion G x i k A| ≤ 8*c*|y-x| * (1/16:ℝ)^k :=
    ((h i k).lip (in_zone.mp hx) (in_zone.mp hy) (chart i k A)).trans_eq (by ring)
  refine (sum_control N _ _ (by positivity) ha).trans_eq ?_
  change _ = Fintype.card (Point N) * (8*c*2) * |y-x|
  ring

theorem mixed (hc : 0 ≤ c) (hξ : |ξ| ≤ 1/4) (hη : |η| ≤ 1/4) (A : Edge N → ℝ)
    (e : Edge N) (u : ℝ) :
    |diff (spread G η) A (Pi.single e u) - diff (spread G ξ) A (Pi.single e u)| ≤
    pull ι c * |u| * |η-ξ| := by
  simp only [diff,spread,add_sub_add_left_eq_sub,← sum_sub_distrib]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (fee_sum hc (last N) e) (abs_nonneg u)) (abs_nonneg _))
  simp only [sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k _ => ?_))
  simp only [portion,transfer,chart_add]
  exact ((h i k).mixed hξ hη (chart i k A) (chart i k (Pi.single e u))).trans
    (mul_le_mul_of_nonneg_right (fee_le hc i k e u) (abs_nonneg _))

end FullRound

end Trails

end Torus

end Exciton
