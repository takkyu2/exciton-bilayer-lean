module

public import Exciton.ThawUnit
public import Exciton.Stiffness

/-! Normalize an arbitrary real direction by the quadratic torque and undo its scale. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]


open Weak
variable {S : ι → ℕ} [∀ i, NeZero (S i)] {m n : ℕ} {β U b C ξ : ℝ} {w : Edge S → ℝ}
    {ρ : ι → ℝ} {K : ι → ℝ}

open Boreas.Vortex

theorem counter_scale (hw : m ≤ Fintype.card (Point S)) (w : Edge S → ℝ)
    (U β : ℝ) (ρ : ι → ℝ) (c : ℝ) :
    stiffness w m U β (c • ρ) (-(c • ρ)) = c^2*stiffness w m U β ρ (-ρ) := by
  have h (σ : ι → ℝ) : angle S (c • σ) = c • angle S σ := by
    funext i
    simp only [angle,Pi.smul_apply,smul_eq_mul]
    ring
  rw [← smul_neg,stiffness,stiffness,h,h,seam_smul,seam_smul,curvature_scale _ hw,mul_div_assoc]

theorem torque_scale (N P : ι → ℕ) [∀ i, NeZero (N i)] (K ρ : ι → ℝ) (c : ℝ) :
    torque N P K (c • ρ) = c^2*torque N P K ρ := by
  simp only [torque,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply,smul_eq_mul]; ring

theorem torque_floor (D : CoolingData K) (N P : ι → ℕ) [∀ i, NeZero (N i)] [∀ i, NeZero (P i)]
    (ρ : ι → ℝ) :
    (Fintype.card (Point N):ℝ)*(∑ i, (ρ i)^2) ≤ torque N P K ρ := by
  refine mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => ?_)) (Nat.cast_nonneg _)
  have hp : 1 ≤ (P i:ℝ) := by exact_mod_cast Nat.succ_le_iff.mpr (NeZero.pos (P i))
  apply le_trans _ (le_mul_of_one_le_left (sq_nonneg _) (D.unitK i))
  rw [mul_pow,mul_pow]
  exact (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hp)).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem torque_factor (D : CoolingData K) (N P : ι → ℕ) [∀ i, NeZero (N i)] [∀ i, NeZero (P i)]
    (hr : ρ ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ torque N P K (c • ρ) = (1/4:ℝ)^2 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hr
  have hp : 0 < ∑ j, (ρ j)^2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero (show ρ i ≠ 0 from hi))
      (single_le_sum (f:=fun j => (ρ j)^2) (fun _ _ => sq_nonneg _) (mem_univ i))
  have ht : 0 < torque N P K ρ := lt_of_lt_of_le (by positivity) (torque_floor D N P ρ)
  refine ⟨(1/4)/Real.sqrt (torque N P K ρ),by positivity,?_⟩
  rw [torque_scale,div_pow,Real.sq_sqrt ht.le,div_mul_cancel₀ _ ht.ne']

end Torus


end Exciton
