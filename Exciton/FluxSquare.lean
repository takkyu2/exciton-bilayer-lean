module

public import Exciton.SwitchTime
public import Exciton.QuadraticTest

/-! The second flux coefficient is a positive quadratic form. -/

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

def dir (i : Bool) (s : ℝ) := if i then -s else s
def vector (D : ℝ → Mat I) (i : Bool) (s : ℝ) := if i then -D (-s) else D s

def test (K : ℝ → Mat I) (P : J → Mat I) (U β : ℝ) (D : ℝ → Mat I) (s t : ℝ) :=
  ∑ i : Bool, ∑ j : Bool, part (K (dir i s)) (K (dir j s)) P U β
    (vector D i s) (vector D j s) t

def energy (K : ℝ → Mat I) (P : J → Mat I) (U β : ℝ) (D : ℝ → Mat I) (t : ℝ) :=
  quad fun s => test K P U β D s t

theorem test_pos [Nonempty I] (K : ℝ → Mat I) (P : J → Mat I) (hu : 0 ≤ U) (ht : t ≤ β)
    (D : ℝ → Mat I) (s : ℝ) : 0 ≤ test K P U β D s t := by
  have h := (gram_exp (fun i => (β-t) • K (dir i s)) P (mul_nonneg (sub_nonneg.mpr ht) hu)
    (fun i => exp (t • K (dir i s)) * vector D i s)).1
  have he (A B : Mat I) :
      generator ((β-t) • A) ((β-t) • B) P ((β-t)*U) = (β-t) • generator A B P U := by
    simp only [generator,cross,bar_smul,smul_kronecker,kronecker_smul,smul_add,smul_smul]
  simp only [Complex.zero_re,Complex.re_sum,he] at h
  simpa only [test,part,independent,Matrix.mul_assoc,cross_mul] using h

theorem test_zero (K : ℝ → Mat I) (P : J → Mat I) (U β : ℝ) (D : ℝ → Mat I) (t : ℝ) :
    test K P U β D 0 t = 0 := by
  simp only [test,Fintype.sum_bool,dir,vector,ite_true,Bool.false_eq_true,ite_false,
    part,neg_zero,cross,bar_neg,kronecker_neg,mul_neg,
    trace_neg,Complex.neg_re,neg_add_cancel,add_zero]

theorem test_joint (hk : ContDiff ℝ ∞ K) (hd : ContDiff ℝ ∞ D) (P : J → Mat I) (U β : ℝ) :
    Joint (test K P U β D) := by
  have ha (i : Bool) : ContDiff ℝ ∞ fun z : ℝ × ℝ => K (dir i z.1) := by
    cases i <;> simp only [dir,ite_true,Bool.false_eq_true,ite_false] <;> fun_prop
  have hb (i : Bool) : ContDiff ℝ ∞ fun z : ℝ × ℝ => vector D i z.1 := by
    cases i <;> simp only [vector,ite_true,Bool.false_eq_true,ite_false] <;> fun_prop
  unfold Joint Function.uncurry test
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  have hL := (tensor (ha i) (contDiff_const (c := 1))).add
    (tensor (contDiff_const (c := 1)) (ha j))
  have hH := hL.add (contDiff_const (c := U • ∑ x, cross (P x) (P x)))
  apply Complex.reCLM.contDiff.comp
  apply (traceLinearMap (I × I) ℝ ℂ).toContinuousLinearMap.contDiff.comp
  exact ((thermal ((contDiff_const.sub contDiff_snd).smul hH)).mul
    (thermal (contDiff_snd.smul hL))).mul (tensor (hb i) (hb j))

theorem energy_pos [Nonempty I] (hk : ContDiff ℝ ∞ K) (hd : ContDiff ℝ ∞ D)
    (P : J → Mat I) (hu : 0 ≤ U) (ht : t ≤ β) : 0 ≤ energy K P U β D t :=
  quad_pos ((test_joint hk hd P U β).left t) (test_pos K P hu ht D) (test_zero ..)

end Winding

end Exciton
