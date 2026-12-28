module

public import Exciton.WeaveBase

/-! The joint local algebra is closed under finite sums, products and matrix exponentials. -/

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

namespace Tied

omit [DecidableEq I] in
theorem mono [DecidableEq T] (h : Tied j s X B H) (hs : s ⊆ r) (hb : B ⊆ C) : Tied j r X C H := by
  induction h with
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | coeff z _ ih => exact ih.coeff z
  | region hm hv => exact .region (hm.mono hs) fun i hi => hv i (fun h => hi (hb h))

omit [DecidableEq I] in
theorem real (h : Tied j s X B H) (u : ℝ) : Tied j s X B (u • H) := by
  rw [← Complex.coe_smul]; exact h.coeff _

omit [DecidableEq I] in
theorem sub (h : Tied j s X B H) (k : Tied j s X B K) : Tied j s X B (H-K) := by
  simpa only [neg_one_smul,← sub_eq_add_neg] using h.add (k.coeff (-1))

omit [DecidableEq I] in
theorem sum {E : Type} (l : Finset E) {A : E → Mat (Fock Z × Word X)}
    (h : ∀ i ∈ l, Tied j s X B (A i)) : Tied j s X B (∑ i ∈ l, A i) := by
  classical
  induction l using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero
  | @insert a l ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem power (h : Tied j s X B H) (n : ℕ) : Tied j s X B (H^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.times h

def space (j : Z → T) (s : Finset T) (X : I → Type)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] (B : Finset I) :
    Submodule ℂ (Mat (Fock Z × Word X)) where
  carrier := {A | Tied j s X B A}
  zero_mem' := zero
  add_mem' := Tied.add
  smul_mem' z _ h := Tied.coeff z h

theorem heat (h : Tied j s X B H) : Tied j s X B (exp H) := by
  have hx := (expSeries_hasSum_exp (𝕂:=ℂ) H).tendsto_sum_nat
  apply (space j s X B).isClosed_of_finiteDimensional.mem_of_tendsto hx
  refine Eventually.of_forall fun n => ?_
  simp only [expSeries_apply_eq]
  exact Tied.sum (Finset.range n) fun i _ => (h.power i).coeff (i.factorial:ℂ)⁻¹

theorem chain {E : Type} (h : Tied j s X B H) {l : List E} {A : E → Mat (Fock Z × Word X)}
    (ha : ∀ a ∈ l, Tied j s X B (A a)) (u : E → ℝ) :
    Tied j s X B (Passage.chain l u A H) := by
  induction l with
  | nil => rw [Passage.nil]; exact one
  | cons a l ih =>
    rw [Passage.cons]
    exact ((ha a (List.mem_cons_self ..)).times (h.real _).heat).times
      (ih fun i hi => ha i (List.mem_cons_of_mem _ hi))

end Tied

end Embed.Layout

end Exciton
