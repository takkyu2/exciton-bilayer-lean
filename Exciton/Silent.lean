module

public import Exciton.SwitchRate

/-! An equality case forces every density record to have zero coherent response. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Winding

open Filter Topology
open scoped ContDiff ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {K D M N : ℝ → Mat I} {P : J → Mat I} {s t U β : ℝ}
variable [Nonempty I] {a : ℝ}

theorem propagate (hk : ContDiff ℝ ∞ K) (hd : ContDiff ℝ ∞ D)
    (hu : 0 < U) (ht : t ≤ β) (ha : a ≤ t)
    (he : energy K P U β D a = 0) : energy K P U β D t = 0 := by
  have h := energy_velocity hk hd P U β
  have hanti := antitoneOn_of_deriv_nonpos (convex_Iic β)
    (fun x _ => (h x).continuousAt.continuousWithinAt)
    (fun x _ => (h x).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [(h x).deriv,neg_mul]
      exact neg_nonpos.mpr (mul_nonneg hu.le (sum_nonneg fun j _ =>
        energy_pos hk (touch_smooth hk hd x (P j)) P hu.le (interior_subset hx))))
  exact le_antisymm ((hanti (ha.trans ht) ht ha).trans he.le) (energy_pos hk hd P hu.le ht)

theorem propagate_density (hk : ContDiff ℝ ∞ K) (hd : ContDiff ℝ ∞ D)
    (hu : 0 < U) (ht : t < β) (ha : a < t)
    (he : energy K P U β D a = 0) (j : J) :
    energy K P U β (touch K D t (P j)) t = 0 := by
  have hz : IsLocalMin (energy K P U β D) t := by
    filter_upwards [gt_mem_nhds ht] with x hx
    exact (propagate hk hd hu ht.le ha.le he).le.trans (energy_pos hk hd P hu.le
      (le_of_lt (show x < β from hx)))
  have h := hz.deriv_eq_zero
  rw [(energy_velocity hk hd P U β t).deriv] at h
  have hs := (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hu.ne')
  exact (sum_eq_zero_iff_of_nonneg (fun i _ =>
    energy_pos hk (touch_smooth hk hd t (P i)) P hu.le ht.le)).mp hs j (mem_univ j)

omit [Nonempty I] in
theorem end_test (K D : ℝ → Mat I) (P : J → Mat I) (U β s : ℝ) :
    test K P U β D s β = Complex.normSq
      ((exp (β • K s) * D s).trace - (exp (β • K (-s)) * D (-s)).trace) := by
  rw [← Complex.ofReal_inj,← Complex.mul_conj]
  simp only [test,Fintype.sum_bool,part,sub_self,zero_smul,exp_zero,one_mul,
    independent,cross_mul,trace_cross,dir,vector,ite_true,Bool.false_eq_true,ite_false,
    mul_neg,trace_neg,map_neg,map_sub,neg_mul,neg_neg,Complex.neg_re]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

theorem end_deriv (hk : ContDiff ℝ ∞ K) (hd : ContDiff ℝ ∞ D)
    (hu : 0 < U) (ha : a ≤ β) (he : energy K P U β D a = 0) :
    deriv (fun s => (exp (β • K s) * D s).trace) 0 = 0 := by
  let F := fun s => (exp (β • K s) * D s).trace
  have hf : ContDiff ℝ ∞ F := (traceLinearMap I ℝ ℂ).toContinuousLinearMap.contDiff.comp
    ((thermal (hk.const_smul β)).mul hd)
  have eq := propagate hk hd hu le_rfl ha he
  simp only [energy,end_test] at eq
  have hc := complex_zero (hf.sub (hf.comp contDiff_id.neg))
    (by simp) eq
  have hf' := (hf.differentiable (by simp) 0).hasDerivAt
  have hn := hf'.sub (((hf.differentiable (by simp) (-0)).hasDerivAt).scomp (0:ℝ)
    (hasDerivAt_id (0:ℝ)).neg)
  change deriv (F - F ∘ Neg.neg) 0 = 0 at hc
  rw [hn.deriv] at hc
  simp only [neg_zero,neg_smul,one_smul,sub_neg_eq_add,← two_mul] at hc
  exact (mul_eq_zero.mp hc).resolve_left (by norm_num)

end Winding

end Exciton
