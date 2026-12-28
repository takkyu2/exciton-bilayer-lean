module

public import Exciton.ExchangePatch
public import Exciton.Insertion

/-! The multiplicative cone dual to a positive one-species test. In particular the Hamiltonian itself need not have entrywise sign. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Kraus

open Spread Filter Topology
open scoped ComplexConjugate Kronecker ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I]
    {R S T A B : Mat (I × I)} {a b : ℝ} {z : ℂ}

def Carrier (T : Mat (I × I)) := ∀ R, Positive R → Positive (R * T)

omit [DecidableEq I] in
theorem basic (A : Mat I) : Carrier (cross A A) := fun _ h => h.attach A

theorem initial : Carrier (1 : Mat (I × I)) := by
  intro R h
  rwa [mul_one]

omit [DecidableEq I] in
theorem empty : Carrier (0 : Mat (I × I)) := by
  intro R _ A
  simp

omit [DecidableEq I] in
theorem Carrier.mul (h : Carrier S) (g : Carrier T) : Carrier (S*T) := by
  intro R f
  rw [← Matrix.mul_assoc]
  exact g _ (h R f)

omit [DecidableEq I] in
theorem Carrier.add (h : Carrier S) (g : Carrier T) : Carrier (S+T) := by
  intro R f A
  rw [Matrix.mul_add,Matrix.add_mul,trace_add]
  exact add_nonneg (h _ f A) (g _ f A)

omit [DecidableEq I] in
theorem Carrier.scale (h : Carrier S) (ha : 0 ≤ a) : Carrier (a • S) := by
  intro R f A
  rw [Matrix.mul_smul,Matrix.smul_mul,trace_smul]
  exact smul_nonneg ha (h _ f A)

omit [DecidableEq I] in
theorem Carrier.weight (h : Carrier S) (hz : 0 ≤ z) : Carrier (z • S) := by
  intro R f A
  rw [Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul]
  exact mul_nonneg hz (h _ f A)

omit [DecidableEq I] in
theorem all {J : Type*} {s : Finset J} {f : J → Mat (I × I)}
    (h : ∀ j ∈ s, Carrier (f j)) : Carrier (∑ j ∈ s, f j) := by
  intro R g A
  rw [Matrix.mul_sum,Matrix.sum_mul,trace_sum]
  exact sum_nonneg fun j hj => h j hj _ g _

theorem Carrier.pow (h : Carrier S) (n : ℕ) : Carrier (S^n) := by
  induction n with
  | zero => rw [pow_zero]; exact initial
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem Carrier.tr (h : Carrier S) : 0 ≤ S.trace.re := by
  have e := h 1 start
  rw [one_mul] at e
  exact e.trace

omit [DecidableEq I] in
theorem limit {J : Type*} {l : Filter J} [l.NeBot] {f : J → Mat (I × I)}
    (hs : Tendsto f l (𝓝 S)) (h : ∀ᶠ j in l, Carrier (f j)) : Carrier S := by
  intro R g A
  exact ge_of_tendsto ((continuous_id.matrix_trace.tendsto _).comp
    ((hs.const_mul R).mul_const (cross A A))) (h.mono fun j hj => hj _ g A)

theorem heat (h : Spread.channel S) (ha : 0 ≤ a) : Carrier (exp (a • S)) :=
  fun R g => h R g a ha

theorem hot (h : Spread.channel S) : Carrier (exp S) := by
  simpa only [one_smul] using heat h zero_le_one

end Kraus

end Exciton
