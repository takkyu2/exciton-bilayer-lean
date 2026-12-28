module

public import Exciton.WeaveHeat

/-! Factorization holds separately for dimension-normalized spin and physical traces. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed.Layout

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
open Desk Filter Topology
open scoped Kronecker
variable {T Z I : Type} [Fintype Z] [DecidableEq Z]
    [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {j : Z → T} {s r : Finset T} {B C : Finset I} {M N : Mat (Fock Z)}
    {V W : (i : I) → Mat (X i)}
    {H K J L : Mat (Fock Z × Word X)}

omit [DecidableEq Z] [Fintype Z] [(i : I) → DecidableEq (X i)] in
theorem tensor_mean (V : ∀ i, Mat (X i)) :
    meanTrace (tensor V) = ∏ i, meanTrace (V i) := by
  rw [meanTrace,tensor_trace,show Fintype.card (Word X) = ∏ i, Fintype.card (X i)
    from Fintype.card_pi,Nat.cast_prod]
  simp only [meanTrace,Finset.prod_div_distrib]

theorem idleOff.commute (h : idleOff B V) (k : idleOff C W) (hd : Disjoint B C) :
    Commute (tensor V) (tensor W) := by
  show tensor V * tensor W = tensor W * tensor V
  rw [tensor_mul,tensor_mul]
  apply congrArg tensor
  funext i
  by_cases hi : i ∈ B
  · rw [k i (disjoint_left.mp hd hi),Matrix.one_mul,Matrix.mul_one]
  rw [h i hi,Matrix.one_mul,Matrix.mul_one]

theorem idleOff.mean [∀ i, Nonempty (X i)] (h : idleOff B V) (k : idleOff C W)
    (hd : Disjoint B C) :
    meanTrace (tensor V * tensor W) = meanTrace (tensor V) * meanTrace (tensor W) := by
  rw [tensor_mul,tensor_mean,tensor_mean,tensor_mean,← Finset.prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ B
  · rw [k i (disjoint_left.mp hd hi),Matrix.mul_one,mean_one,mul_one]
  rw [h i hi,Matrix.one_mul,mean_one,one_mul]

namespace Tied
variable [DecidableEq T]

omit [DecidableEq T] in
theorem commute (h : Tied j s X B H) (k : Tied j r X C K)
    (hs : Disjoint s r) (hd : Disjoint B C) : Commute H K := by
  induction h with
  | add _ _ h₁ h₂ => exact h₁.add_left h₂
  | coeff z _ ih => exact ih.smul_left z
  | region hm hv =>
    induction k with
    | add _ _ h₁ h₂ => exact h₁.add_right h₂
    | coeff z _ ih => exact ih.smul_right z
    | region hn hw =>
      rw [Commute,SemiconjBy,← mul_kronecker_mul,← mul_kronecker_mul,
        (hm.commute hn hs).eq,(hv.commute hw hd).eq]

theorem separated [∀ i, Nonempty (X i)] (h : Tied j s X B H) (k : Tied j r X C K)
    (hs : Disjoint s r) (hd : Disjoint B C) :
    meanTrace (H*K) = meanTrace H * meanTrace K := by
  induction h with
  | add _ _ h₁ h₂ =>
    rw [Matrix.add_mul,show ∀ A B : Mat (Fock Z × Word X),
      meanTrace (A+B) = meanTrace A + meanTrace B by simp [meanTrace,add_div]]
    rw [h₁,h₂]; simp only [meanTrace,trace_add,add_div,add_mul]
  | coeff z _ ih =>
    rw [Matrix.smul_mul]; unfold meanTrace at *
    rw [trace_smul,trace_smul,smul_eq_mul,smul_eq_mul, mul_div_assoc,ih]; ring
  | region hm hv =>
    induction k with
    | add _ _ h₁ h₂ =>
      rw [Matrix.mul_add,show ∀ A B : Mat (Fock Z × Word X),
        meanTrace (A+B) = meanTrace A + meanTrace B by simp [meanTrace,add_div]]
      rw [h₁,h₂]; simp only [meanTrace,trace_add,add_div,mul_add]
    | coeff z _ ih =>
      rw [Matrix.mul_smul]; unfold meanTrace at *
      rw [trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,mul_div_assoc,ih]; ring
    | region hn hw =>
      rw [← mul_kronecker_mul,paired_mean,paired_mean,paired_mean,hm.separated hn hs,hv.mean hw hd]
      ring

end Tied

end Embed.Layout

end Exciton
