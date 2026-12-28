module

public import Exciton.BlockSecond

/-! Form bound separating suppressed high excitations and the bulk cubic term. -/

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

theorem Interaction.primary (h : Interaction A R V N Δ a b)
    (hp : ∀ i, Cut (P₀ i))
    (hh : ∀ i, first A R V i = (1-P₀ i)*V i*(1-P₀ i)) (t : ℝ) :
    Guard (t • ∑ e, first A R V e) ((b*|t|) • defects P₀) := by
  have he (i : E) : Guard (first A R V i) (b • (1-P₀ i)) := by
    rw [hh]
    exact (hp i).flip.high (h.v_norm i)
  have hx := (Guard.sum univ (fun e _ => he e)).scale t
  rwa [← smul_sum,smul_smul,mul_comm |t|] at hx

def converted (A : Mat I) (R V : E → Mat I) (t : ℝ) :=
  actBy (t • ∑ i, R i) (A + t • ∑ e, V e)

def overhead (a b : ℝ) (Δ : ℕ) := 8*b*a^2*Δ^2 + 6*a*b*Δ
def premium (a b : ℝ) (Δ : ℕ) := b+12*a*b*Δ

theorem Interaction.suppressed [DecidableEq E]
    (h : Interaction A R V N Δ a b) (hk : Cover N)
    (hp : ∀ i, Cut (P₀ i)) (hc : ∀ i j, Commute (P₀ i) (P₀ j))
    (hh : ∀ i, first A R V i = (1-P₀ i)*V i*(1-P₀ i))
    (ht : |t| ≤ 1) (hr : 2*a*Δ*|t| ≤ 1/2) :
    Guard (converted A R V t - (A + t^2 • restricted P₀ A R V N))
      ((premium a b Δ*|t|) • defects P₀ +
        (Fintype.card E * (overhead a b Δ*|t|^3)) • (1:Mat I)) := by
  have hs := h.second_cost hk hp hc ht
  have he := (Guard.norm (h.cubic hr)).add ((h.primary hp hh t).add hs)
  unfold combinedSecond at he
  convert he using 1
  · unfold converted
    rw [smul_sub]; abel
  · unfold premium overhead; module


end Circuit

end Exciton
