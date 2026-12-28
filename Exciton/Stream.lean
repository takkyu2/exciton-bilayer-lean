module

public import Exciton.LayerCount
public import Exciton.DistrictControl

/-! Holomorphic bounds for ordered stacks, with no cost for the unchanged layers. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Cascade

open Cold Magnet Virtual Circuit Defect Thermal Embed Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {I T ι : Type} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
    [Fintype ι] [DecidableEq ι] {n d L : ℕ} {G : Links T ι}
    {A B X : Mat I} {M Q : Fin n → Mat I}

variable {V : (T → ℂ) → Mat I} {p : Fin n × T} {S : Finset (Fin n × T)}

def stream (V : (T → ℂ) → Mat I) (z : (Fin n × T) → ℂ) :=
  row fun j => V fun a => z (j,a)

theorem stream_mask (V : (T → ℂ) → Mat I) (S : Finset (Fin n × T)) :
    stream V (mask S) = row (fun j => V (mask (atTime S j))) := by
  unfold stream
  simp_rw [time_mask]

theorem stream_unit (V : (T → ℂ) → Mat I) (n : ℕ) :
    stream V (mask (univ : Finset (Fin n × T))) = V (mask univ)^n := by
  rw [stream_mask]
  have he (j : Fin n) : atTime univ j = (univ:Finset T) := by ext; simp [atTime_mem]
  simp_rw [he]
  exact row_const _ _

def Tame (V : (T → ℂ) → Mat I) (L : ℕ) : Prop :=
  (∀ z : ℂ → T → ℂ, (∀ a, Differentiable ℂ fun w => z w a) →
    Differentiable ℂ fun w => V (z w)) ∧
  ∀ S : Finset T, ∀ z : T → ℂ, (∀ i, ‖z i‖ ≤ radius L) →
    (∀ i ∉ S, z i = 1) → ‖V z‖ ≤ Real.exp (S.card * cost L)

theorem Tame.control [Nonempty I] (hv : Tame V L) (n : ℕ) (ℓ : Mat I →L[ℂ] ℂ)
    (A : Mat I) :
    Control (mixed (fun S : Finset (Fin n × T) => ℓ (A * stream V (mask S))))
      univ (‖ℓ‖ * ‖A‖) L := by
  apply region_bound (f:=fun z => ℓ (A * stream V z)) _ (by positivity)
  · intro S z hz ho
    apply (ℓ.le_opNorm _).trans
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_mul_le ..).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) (norm_nonneg _)
    have he : ∑ j, ((atTime S j).card:ℝ) * cost L = S.card * cost L := by
      rw [← Finset.sum_mul,← Nat.cast_sum,time_card]
    rw [← he]
    exact row_le (fun j => hv.2 (atTime S j) _ (fun _ => hz _) fun i hi =>
      ho (j,i) (mt atTime_mem.mpr hi))
  intro x i
  apply ℓ.differentiable.comp
  apply Differentiable.const_mul
  unfold stream
  apply row_diff
  intro j
  apply hv.1
  intro a
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  fun_prop

end Cascade

end Exciton
