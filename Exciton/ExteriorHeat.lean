module

public import Exciton.ExteriorAlgebra

/-! Continuity of the mixed representation at arbitrary heat times. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed.Layout

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β x ε C ρ : ℝ}
    {G : Links T ι} {g : Net Z R} {α : R → ι} {θ : R → ℝ} {δ ϕ : ι → ℝ}
    {V : ι → Mat (Fock Z)} {s r : Finset T} {F I J B : Finset ι}
    {M N : Mat (Fock Z)} {R₀ : ℝ}
variable (D : Layout T Z U)
open Defect Coupled Desk
open scoped Kronecker
variable {Y : Type} [Fintype Y] [DecidableEq Y]
    {e : Y ≃ D.Config} {H K : Mat D.Config} {A B : Mat (Fock Z)}
    {J L : Mat (Fock Z × Y)}

open Filter Topology

namespace Transfer
variable {D}

theorem real (h : D.Transfer e s M J) (z : ℝ) : D.Transfer e s (z • M) (z • J) := by
  simp only [← Complex.coe_smul]
  exact h.coeff _

theorem sub (h : D.Transfer e s M J) (k : D.Transfer e s N L) :
    D.Transfer e s (M-N) (J-L) := by
  simpa only [neg_one_smul,← sub_eq_add_neg] using h.add (k.coeff (-1))

theorem pow (h : D.Transfer e s M J) (n : ℕ) : D.Transfer e s (M^n) (J^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact initial e s
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.times h

theorem sum {E : Type} (F : Finset E) {U : E → Mat (Fock Z)} {V : E → Mat (Fock Z × Y)}
    (h : ∀ i ∈ F, D.Transfer e s (U i) (V i)) :
    D.Transfer e s (∑ i ∈ F, U i) (∑ i ∈ F, V i) := by
  classical
  induction F using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact zero e s
  | @insert i F hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

def pairs (e : Y ≃ D.Config) (s : Finset T) : Submodule ℂ (Mat (Fock Z) × Mat (Fock Z × Y)) where
  carrier := {p | D.Transfer e s p.1 p.2}
  zero_mem' := zero e s
  add_mem' h k := Transfer.add h k
  smul_mem' z _ h := Transfer.coeff z h

theorem heat (h : D.Transfer e s M J) : D.Transfer e s (exp M) (exp J) := by
  have hx := expSeries_hasSum_exp (𝕂:=ℂ) M
  have hy := expSeries_hasSum_exp (𝕂:=ℂ) J
  have ht := hx.tendsto_sum_nat
  have hu := hy.tendsto_sum_nat
  apply (pairs e s).isClosed_of_finiteDimensional.mem_of_tendsto (ht.prodMk_nhds hu)
  refine Eventually.of_forall fun n => ?_
  simp only [expSeries_apply_eq]
  exact Transfer.sum (Finset.range n) fun i _ => (h.pow i).coeff (i.factorial:ℂ)⁻¹

end Transfer

end Embed.Layout

end Exciton
