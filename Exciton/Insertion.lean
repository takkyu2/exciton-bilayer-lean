module

public import Exciton.Survey
public import Exciton.Positive

/-! Insertion of a single local occupation, uniformly over all inverse temperatures above a positive lower bound. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Spread

open scoped ComplexConjugate Kronecker ComplexOrder
open Filter Topology
variable {I : Type} [Fintype I] [DecidableEq I]
    {R S T : Mat (I × I)} {A B P : Mat I} {a b r t : ℝ}
variable {β U : ℝ}

def channel (T : Mat (I × I)) :=
  ∀ R : Mat (I × I), Positive R → ∀ t : ℝ, 0 ≤ t → Positive (R * exp (t • T))

theorem channel.heat (h : channel T) (ht : 0 ≤ t) : Positive (exp (t • T)) := by
  simpa only [one_mul] using h 1 start t ht

theorem channel.two (h : channel R) (k : channel S) (A P : Mat I) (hb : 0 ≤ β)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ Spread.two (β • R) (β • S) (cross P P) (cross A A) t := by
  simp only [Spread.two,bridge,smul_smul]
  exact ((k _ ((h.heat (mul_nonneg ht.1 hb)).attach P) _
    (mul_nonneg (sub_nonneg.mpr ht.2) hb)) A).1

theorem two_deriv (he : R = S - U • cross P P) (A : Mat I) (β t : ℝ) :
    HasDerivAt (two (β • R) (β • S) 1 (cross A A))
      (-(β*U) * two (β • R) (β • S) (cross P P) (cross A A) t) t := by
  apply (two_left ..).congr_deriv
  rw [mul_one,one_mul,← smul_sub,he,sub_right_comm,sub_self,zero_sub,
    smul_neg,smul_smul]
  simp only [two,bridge,Matrix.mul_neg,Matrix.mul_smul,Matrix.smul_mul,
    trace_neg,trace_smul,Complex.neg_re,Complex.smul_re,smul_eq_mul,neg_mul]

theorem channel.omit_le (h : channel R) (k : channel S) (he : R = S - U • cross P P)
    (hu : 0 < U) (hb : 0 < β) : (exp (β • R)).trace.re ≤ (exp (β • S)).trace.re := by
  have hd (t : ℝ) := two_deriv he 1 β t
  have hn := antitoneOn_of_deriv_nonpos (convex_Icc (0:ℝ) 1)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [(hd x).deriv,neg_mul]
      exact neg_nonpos.mpr (mul_nonneg (mul_pos hb hu).le
        (h.two k _ _ hb.le (interior_subset hx))))
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa [Spread.two,bridge] using hn

theorem two_initial (R S : Mat (I × I)) (A P : Mat I) :
    two R S (cross P P) (cross A A) 0 / (exp S).trace.re = score (exp S) (A*P) := by
  simp only [two,bridge,zero_smul,exp_zero,one_mul,sub_zero,one_smul]
  rw [Matrix.mul_assoc,trace_mul_comm (cross P P),Matrix.mul_assoc,cross_mul]
  rfl

theorem insert_score (h : channel R) (k : channel S) (he : R = S - U • cross P P)
    (hR : R.IsHermitian) (hS : S.IsHermitian) (hz : 0 < (exp (β • S)).trace.re)
    (hr : 0 < r) (hb : r ≤ β) (hu : 0 < U)
    (ha : Bound A a) (ha' : 0 ≤ a) (hp : Bound P 1)
    (hd : Bound (R * cross P P - cross P P * S) b) :
    score (exp (β • S)) (A*P) ^ 2 ≤ 2 * factor r a b / U * score (exp (β • S)) A := by
  let Z := (exp (β • S)).trace.re
  let J := cross P P
  let F (X : Mat (I × I)) (t : ℝ) := two (β • R) (β • S) X (cross A A) t / Z
  have hf (t : ℝ) : HasDerivAt (F 1) (-(β*U)*F J t) t := by
    simpa only [F,J,mul_div_assoc] using! (two_deriv he A β t).div_const Z
  have hg (t : ℝ) := (two_left (β • R) (β • S) J (cross A A) t).div_const Z
  have h₀ : F 1 0 = score (exp (β • S)) A := by simp [F,two,bridge,score,mixed,Z]
  have hj : F J 0 = score (exp (β • S)) (A*P) := two_initial ..
  have hβ := hr.trans_le hb
  have h₁ : (β • R).IsHermitian := hR.smul (by simp [IsSelfAdjoint])
  have h₂ : (β • S).IsHermitian := hS.smul (by simp [IsSelfAdjoint])
  rw [← h₀,← hj]
  refine slope_charge hr hb hu (fun t ht => div_nonneg ?_ hz.le) hf
    (fun t => (hg t).differentiableAt) ?_ ?_ ?_
  · simpa only [cross_one] using h.two k A 1 hβ.le ht
  · rw [hj]
    exact (k.heat hβ.le).score_nonneg hz _
  · rw [hj]
    apply score_upper h₂ hz _ ha'
    simpa using ha.mul hp
  intro t ht
  have hl := two_control h₁ h₂ hd (ha.cross ha ha') (h.omit_le k he hu hβ) le_rfl ht
  change |deriv (fun t => two (β • R) (β • S) J (cross A A) t / Z) t| ≤ _
  rw [(hg t).deriv,Matrix.smul_mul,Matrix.mul_smul,← smul_sub]
  have he' (X : Mat (I × I)) : two (β • R) (β • S) (β • X) (cross A A) t =
      β * two (β • R) (β • S) X (cross A A) t := by
    simp only [two,bridge,Matrix.mul_smul,Matrix.smul_mul,trace_smul,Complex.smul_re,smul_eq_mul]
  rw [he',abs_div,abs_mul,abs_of_pos hβ,abs_of_pos hz,div_le_iff₀ hz]
  exact (mul_le_mul_of_nonneg_left hl hβ.le).trans_eq (by ring)


end Spread

end Exciton
