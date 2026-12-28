module

public import Exciton.SeamPull

/-! Distribute a physical seam over the interfaces between cells. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Tile

open Torus Magnet Cold Embed
open scoped ComplexOrder ComplexConjugate
variable {ι T : Type} [DecidableEq ι] [Fintype ι] [DecidableEq T] [Fintype T]
    {P N : ι → ℕ} [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
    {U h t : ℝ} {m n r k l p : ℕ} (D : Layout T (Point P) U)


def cellPhase (P N : ι → ℕ) [∀ i, NeZero (P i)] [∀ i, NeZero (N i)] (r : ι → ℝ)
    (e : Bond P N) := if P e.2 ∣ (e.1 e.2).val + 1 then (P e.2:ℝ)*r e.2 else 0

def ramp (P N : ι → ℕ) [∀ i, NeZero (P i)] [∀ i, NeZero (N i)] (r : ι → ℝ)
    (x : Box P N) := ∑ i, ((cell P N x i).val:ℝ) * ((P i:ℝ)*r i)

theorem ramp_change (r : ι → ℝ) (w : Bond P N → ℝ) :
    seam (fun i => P i * N i) (angle (fun i => P i * N i) r) +
      grad (grid w) (ramp P N r) = cellPhase P N r := by
  funext e
  obtain ⟨x,i⟩ := e
  simp only [Pi.add_apply,seam,angle,grad,grid,ramp,cellPhase,← Finset.sum_sub_distrib]
  rw [sum_eq_single i]
  · by_cases h : P i ∣ (x i).val + 1
    · rw [cell_succ,ite_eq_left h,ite_eq_left h,Plane.plus_one_val]
      simp only [← wrap_iff x i h]
      split_ifs with hv
      · have hv' := (wrap x i hv).2
        rw [Nat.cast_mul,← show ((cell P N x i).val:ℝ) + 1 = N i from by exact_mod_cast hv',Nat.cast_zero]
        ring
      push_cast
      ring
    have hn : (x i).val+1 ≠ P i*N i := fun he => h (wrap x i he).1
    rw [cell_succ,ite_eq_right h,ite_eq_right h,ite_eq_right hn,add_zero,sub_self,add_zero]
  · intro j _ hj
    rw [cell_ne x hj,sub_self]
  · simp

def rampLimit (P : ι → ℕ) := (∑ i, (P i:ℝ))^2 * Fintype.card ι

omit [Fintype T] in
theorem cellPhase_sq (r : ι → ℝ) (hr : ∀ i, |r i| ≤ 1) :
    ∑ e : Light D N, cellPhase P N r e.val ^ 2 ≤
      rampLimit P * Fintype.card (Box P N) := by
  let M := ∑ i, (P i : ℝ)
  have hm : 0 ≤ M := by unfold M; positivity
  have hx (e : Light D N) : |cellPhase P N r e.val| ≤ M := by
    unfold cellPhase
    split
    · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (hr _)).trans
        (single_le_sum (f:=fun i => (P i:ℝ)) (fun i _ => Nat.cast_nonneg _) (mem_univ _))
    simpa only [abs_zero] using hm
  have ht : Fintype.card (Light D N) ≤ Fintype.card (Box P N) * Fintype.card ι := by
    rw [← Fintype.card_prod]
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  calc
    _ ≤ ∑ _e : Light D N, M^2 := sum_le_sum fun e _ => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hx e) 2
    _ = (Fintype.card (Light D N):ℝ) * M^2 := by simp
    _ ≤ ((Fintype.card (Box P N):ℝ)*Fintype.card ι) * M^2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (sq_nonneg _)
    _ = _ := by unfold M rampLimit; ring


end Tile

end Exciton
