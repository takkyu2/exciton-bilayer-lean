module

public import Exciton.Flip

/-! Bare microscopic inputs for any set of gapped component contacts. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Circuit

open Weak Virtual
open scoped ComplexOrder ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B C D P Q S : Mat I} {W : Matrix I J ℂ} {a b c d t : ℝ}
variable {E : Type} [Fintype E] {R V F : E → Mat I}
variable {N : E → Finset E} {Δ : ℕ} {T : Finset E} {e : E}
open scoped MatrixOrder
variable {P₀ H₀ : E → Mat I} {γ : ℝ}

/-- Assumptions on the unperturbed terms and bare contacts. The sign operators
    are the parities of the individual components' total particle and hole counts. -/
structure Parts (A : Mat I) (H₀ P₀ V : E → Mat I) (N : E → Finset E) (Δ : ℕ)
    (γ b : ℝ) : Prop where
  well : ∀ i, Well (H₀ i) (P₀ i) γ
  positive : 0 < γ
  adj : A.IsHermitian
  total : ∀ i, Commute (H₀ i) A
  other : ∀ i, Commute (V i) (A-H₀ i)
  pair : ∀ i j, Commute (H₀ i) (H₀ j)
  cover : Cover N
  degree : ∀ i, (N i).card ≤ Δ
  away : ∀ i j, i ∉ N j → Commute (H₀ i) (V j) ∧ Commute (V i) (V j)
  size : 0 ≤ b
  bounded : ∀ i, ‖V i‖ ≤ b
  parity : ∀ i j, ∃ S : Mat I, Commute S (H₀ i) ∧ Commute S (H₀ j) ∧
    S*P₀ i = P₀ i ∧ P₀ i*S = P₀ i ∧ Flips S (V i) ∧ (i ≠ j → Commute S (V j))

namespace Parts
variable (h : Parts A H₀ P₀ V N Δ γ b)

def generator (h : Parts A H₀ P₀ V N Δ γ b) (i : E) := (h.well i).pivot (V i)
def effective (h : Parts A H₀ P₀ V N Δ γ b) (i : E) :=
  -(P₀ i * V i * green (h.well i).adj * V i * P₀ i)

include h

omit [Fintype E] in
theorem zero (i : E) : P₀ i * V i * P₀ i = 0 := by
  obtain ⟨S,_,_,hl,hr,hv,_⟩ := h.parity i i
  exact hv.sandwich hl hr

omit [Fintype E] in
theorem leading (i : E) :
    first A h.generator V i = (1-P₀ i)*V i*(1-P₀ i) :=
  (h.well i).common (h.total i) (h.other i) (h.zero i)

omit [Fintype E] in
theorem cuts (i j : E) : Commute (P₀ i) (P₀ j) :=
  (h.well i).projection_commutes ((h.well j).projection_commutes (h.pair j i)).symm

omit [Fintype E] in
theorem same (i : E) : keepAt P₀ (exchange h.generator V (first A h.generator V)) i i =
    h.effective i := by
  rw [keepAt,(h.well i).cut.square,exchange,h.leading]
  exact (h.well i).paired _

end Parts


end Circuit

end Exciton
