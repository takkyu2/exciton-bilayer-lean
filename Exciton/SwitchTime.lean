module

public import Exciton.FreePair

/-! Change the boundary separating the interacting and free imaginary-time intervals. -/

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

def slide (A B : Mat I) (t : ℝ) := exp (-(t • A)) * B * exp (t • A)

def pick (K : ℝ → Mat I) (p : Mat I) (t s : ℝ) := slide (K s) p t

def part (A B : Mat I) (P : J → Mat I) (U β : ℝ) (D M : Mat I) (t : ℝ) :=
  (exp ((β-t) • generator A B P U) * exp (t • decoupled A B) * cross D M).trace.re

theorem slide_cancel (A B D : Mat I) (t : ℝ) :
    exp (t • A) * (slide A B t * D) = B * (exp (t • A) * D) := by
  rw [slide,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl _).neg_right,add_neg_cancel,exp_zero,one_mul,
    Matrix.mul_assoc]

theorem slide_joint (hk : ContDiff ℝ ∞ K) (p : Mat I) :
    Joint (fun s t => pick K p t s) :=
  ((thermal (contDiff_snd.smul (hk.comp contDiff_fst)).neg).mul contDiff_const).mul
    (thermal (contDiff_snd.smul (hk.comp contDiff_fst)))

theorem slide_velocity (A B : Mat I) :
    HasDerivAt (slide A B) (B * A - A * B) 0 := by
  have h := ((hasDerivAt_exp_smul_const (-A) (0:ℝ)).mul_const B).fun_mul
    (hasDerivAt_exp_smul_const A (0:ℝ))
  simpa only [slide,smul_neg,neg_zero,zero_smul,exp_zero,one_mul,mul_one,neg_mul,
    sub_eq_neg_add] using! h

theorem part_velocity (A B : Mat I) (P : J → Mat I) (U β : ℝ) (D M : Mat I) (t : ℝ) :
    HasDerivAt (part A B P U β D M)
      (-U * ∑ j, part A B P U β (slide A (P j) t * D) (slide B (P j) t * M) t) t := by
  let H := generator A B P U
  let L := decoupled A B
  let R := exp ((β-t) • H)
  let S := exp (t • L)
  have h := (((hasDerivAt_exp_smul_const H (β-t)).scomp t
    ((hasDerivAt_id' t).const_sub β)).fun_mul (hasDerivAt_exp_smul_const' L t)).mul_const
      (cross D M)
  have h' : HasDerivAt (part A B P U β D M) (R * (L-H) * S * cross D M).trace.re t := by
    apply (Complex.reCLM.comp (traceLinearMap (I × I) ℝ ℂ).toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t
    convert h using 1 <;> try rfl
    change R * (L-H) * S * cross D M = ((-1:ℝ) • (R * H) * S + R * (L * S)) * cross D M
    simp only [neg_smul,one_smul,neg_mul,mul_neg,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc,sub_eq_neg_add]
  have hd : L - H = -U • ∑ j, cross (P j) (P j) := by
    unfold L H generator decoupled
    simp
  have hc (j : J) : cross (P j) (P j) * (S * cross D M) =
      S * cross (slide A (P j) t * D) (slide B (P j) t * M) := by
    unfold S L
    simp only [independent,cross_mul,slide_cancel]
  apply h'.congr_deriv
  rw [hd]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Finset.mul_sum,Finset.sum_mul,Matrix.mul_assoc,
    hc,part,trace_smul,trace_sum,Complex.smul_re,Complex.re_sum,smul_eq_mul]
  rfl

end Winding

end Exciton
