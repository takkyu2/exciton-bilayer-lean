module

public import Exciton.DriftPin

/-! The compact source weights and translated observables are unchanged by removing the zero mode. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex.Drift
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open MeasureTheory Filter Topology Real
variable {W U : (Point N → ℝ) → ℝ} {θ : Point N → ℝ} {K ρ : ι → ℝ} {P : ι → ℕ}


theorem cos_shift (u v a : ℝ) (k j : ℤ) :
    cos ((u+a-k*(2*π))-(v+a-j*(2*π))) = cos (u-v) := by
  rw [show (u+a-k*(2*π))-(v+a-j*(2*π)) = u-v+((j-k:ℤ):ℝ)*(2*π) by
    rw [Int.cast_sub]; ring,cos_add_int_mul_two_pi]

theorem loss_invariant (y : Point N) : Invariant (lossFactor y) := by
  intro θ a k
  simp only [lossFactor,cos_shift]

theorem loss_range (y : Point N) (θ : Point N → ℝ) : lossFactor y θ ∈ Set.Icc (1:ℝ) 3 := by
  have hm : 0 < (Fintype.card (Point N):ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨le_add_of_nonneg_right (div_nonneg (sum_nonneg fun _ _ =>
    sub_nonneg.mpr (cos_le_one _)) hm.le),?_⟩
  unfold lossFactor
  apply add_le_of_le_sub_left
  rw [div_le_iff₀ hm]
  refine (sum_le_card_nsmul _ _ 2 (fun x _ => by
    linarith only [neg_one_le_cos (θ x - θ (x+y))])).trans ?_
  rw [card_univ,nsmul_eq_mul]; linarith

open Knots Torus.Trails
variable {G : ℂ → (Point N → ℝ) → ℝ} {c D : ℝ} {K₀ : Edge N → Edge N → ℝ}

theorem low_invariant (h : Centered G c) (b : Basin (spread G) K₀ (sizeR N) D)
    (K : ι → ℝ) (P : ι → ℕ) : Invariant (lowWeight K P b.low) := by
  intro θ a k
  have he : Trails.slope (fun i => θ i + a - k i*(2*π)) =
      fun e => Trails.slope θ e - ((k e.1 - k (tip e):ℤ):ℝ)*(2*π) := by
    funext e
    simp only [Trails.slope,Int.cast_sub]; ring
  rw [lowWeight,lowWeight,he,all_turns (low_turn b h.shift) (Trails.slope θ)
    (fun e => k e.1-k (tip e))]
  simp only [spinCost,Pi.zero_apply,mul_zero,sub_zero,cos_shift]

theorem low_continuous (w : CoolingData K) (h : Centered G c)
    (b : Basin (spread G) K₀ (sizeR N) D) (P : ι → ℕ) :
    Continuous (fun t => lowWeight K P b.low (unitAngle t)) := by
  simp_rw [← gauge_angles w.root P]
  exact (factor_cont _ (low_cont h b w.room)).comp (angle_cont _ _)

end Exciton.Boreas.Vortex.Drift
