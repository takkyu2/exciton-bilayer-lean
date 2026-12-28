module

public import Exciton.Disk

/-! Bound the analytic current by an extensive cost times the physical partition function. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace Filter Topology
namespace Exciton.Weak
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {g : Net X E} {m : ℕ}
    {U β b C d t s u v r : ℝ} {z : ℂ} {A B : E → ℝ}

open Expansion

def extensive (_g : Net X E) (β b : ℝ) := 1 + (Fintype.card E:ℝ)*(12*|β| *b)

omit [DecidableEq X] [Fintype X] in
theorem extensive_ge (g : Net X E) (β : ℝ) (hb : 0 ≤ b) : 1 ≤ extensive g β b := by
  unfold extensive; exact le_add_of_nonneg_right (by positivity)

theorem current_local (hg : Proper g) (hm : m ≤ Fintype.card X) (U : ℝ)
    (hb : 0 ≤ b) (hc : ∀ i, |g.amp i| ≤ b) (ha : ∀ i, |A i| ≤ 1) (hd : ∀ i, |B i| ≤ 1)
    (he : extensive g β b ≤ C) (hz : ‖z‖ ≤ 1/C) :
    ‖currentSum g m U β A B z‖ ≤ 3*C*Z g m U β 0 0 := by
  let _ := fixed_nonempty hm
  have h₁ := (extensive_ge g β hb).trans he
  have h₂ : 0 < C := by linarith
  have hz' : ‖z‖ ≤ 1 := hz.trans (by rw [div_le_iff₀ h₂,one_mul]; exact h₁)
  have hh : Bound (matrix g m U β A B z-matrix g m U β A B 0) 1 := by
    rw [matrix,matrix,add_sub_add_left_eq_sub,← sum_sub_distrib]
    apply (Bound.sum univ (r:=fun _ => 12*|β| *b*‖z‖) (fun i _ =>
      (bond_delta g m β (ha i) (hd i) hz').mono (by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg β]) (abs_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (hc i) (by positivity))))).mono
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
    unfold extensive at he
    exact (mul_le_mul (by linarith : (Fintype.card E:ℝ)*(12*|β| *b) ≤ C)
      hz (norm_nonneg _) h₂.le).trans_eq (by field_simp)
  have hh' : Bound (∑ i, current g m β A B z i) C := by
    apply (Bound.sum univ (r:=fun _ => 12*|β| *b) (fun i _ =>
      (current_disk g m β (ha i) (hd i) hz').mono (mul_le_mul_of_nonneg_left (hc i) (by positivity)))).mono
    rw [sum_const,card_univ,nsmul_eq_mul]
    unfold extensive at he
    linarith
  rw [matrix_zero hg] at hh
  apply (trace_near (H_scale g m U β 0 0) hh hh' h₂.le).trans
  change C*(Real.exp 1 * Z g m U β 0 0) ≤ _
  linarith only [mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3)
    (mul_pos h₂ (Z_pos g hm U β 0 0)).le]

end Exciton.Weak
