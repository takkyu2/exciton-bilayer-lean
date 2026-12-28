module

public import Exciton.MovingHeat
public import Exciton.RowHeat

/-! Monotonicity of the even Schatten moments under left contraction. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Ribbon

open Embed Cold Virtual Magnet Circuit Thermal Cascade
open scoped ComplexOrder MatrixOrder ComplexConjugate
open Filter Topology
variable {I : Type} [Fintype I] [DecidableEq I]
    {A B C H S : Mat I} {k n m : ℕ} {b c u v τ : ℝ}

theorem tangents {F : ℝ → Mat I} {x : ℝ} (h : HasDerivAt F B x) (n : ℕ) :
    ∃ D : Mat I, HasDerivAt (fun t => F t ^ (n+1)) D x ∧
    ∀ k : ℕ, ((F x)^k * D).trace = ((n:ℂ)+1) * ((F x)^(k+n) * B).trace := by
  induction n with
  | zero => exact ⟨B,by simpa,by simp⟩
  | succ n ih =>
    obtain ⟨D,hd,he⟩ := ih
    refine ⟨D * F x + F x ^ (n+1) * B,by simpa only [pow_succ _ (n+1)] using! hd.fun_mul h,?_⟩
    intro k
    rw [Matrix.mul_add,trace_add,← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,
      ← pow_succ',he,← pow_add,show k+1+n=k+(n+1) by omega]
    push_cast
    ring

theorem power_order (ha : 0 ≤ A) (hab : A ≤ B) (n : ℕ) :
    (A^n).trace.re ≤ (B^n).trace.re := by
  cases n with
  | zero => simp
  | succ n =>
    let F (t : ℝ) := A + t • (B-A)
    let g (t : ℝ) := (F t ^ (n+1)).trace.re
    have hd (t : ℝ) : HasDerivAt g (((n:ℂ)+1) * ((F t)^n * (B-A)).trace).re t := by
      have h : HasDerivAt F (B-A) t := by
        simpa only [one_smul] using! (((hasDerivAt_id' t).smul_const (B-A)).const_add A)
      obtain ⟨D,hD,he⟩ := tangents h n
      have he' := he 0
      rw [pow_zero,Matrix.one_mul,zero_add] at he'
      rw [← he']
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
        ((traceLinearMap I ℝ ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hD)
    have hm : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      intro t ht
      have ht' : 0 ≤ t := interior_subset ht
      have hf : (F t).PosSemidef := Matrix.nonneg_iff_posSemidef.mp
        (add_nonneg ha (smul_nonneg ht' (sub_nonneg.mpr hab)))
      have hp := (positive_trace (hf.pow n) (Matrix.le_iff.mp hab)).1
      rw [(hd t).deriv]
      simp only [Complex.mul_re,Complex.add_re,Complex.add_im,Complex.natCast_im,
        Complex.one_im,Complex.natCast_re,Complex.one_re,zero_add,zero_mul,sub_zero]
      exact mul_nonneg (by positivity) hp
    simpa [g,F] using hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_le_one

end Ribbon

end Exciton
