module

public import Exciton.BlockCounting

/-! Uniform form estimate for the entire second order part outside the local low subspaces. -/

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

def defects (P₀ : E → Mat I) := ∑ e, (1-P₀ e)

theorem pay_sum (hk : Cover N) (hd : ∀ e, (N e).card ≤ Δ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : ∀ i, Cut (P₀ i)) (t : ℝ) :
    (∑ j, ∑ i ∈ N j, pay P₀ t a b i j) ≤
      (12*a*b*Δ*|t|) • defects P₀ +
        (Fintype.card E * (6*a*b*Δ*|t|^3)) • (1:Mat I) := by
  have h₁ := hk.combined hd (fun i => 1-P₀ i) (fun i => (hp i).flip.ge)
  have h₂ := incidence_bound hd (fun _ => (1:Mat I)) (fun _ => zero_le_one)
  have hs := add_le_add (smul_le_smul_of_nonneg_left h₁ (show 0 ≤ 6*a*b*|t| by positivity))
    (smul_le_smul_of_nonneg_left h₂ (show 0 ≤ 6*a*b*|t|^3 by positivity))
  simp only [pay,sum_add_distrib,← smul_sum]
  have ho : (∑ _j : E, (1:Mat I)) = (Fintype.card E:ℝ) • (1:Mat I) := by
    rw [sum_const,card_univ,Nat.cast_smul_eq_nsmul]
  simp only [sum_add_distrib,ho] at hs
  apply hs.trans_eq
  unfold defects
  module

def restricted (P₀ : E → Mat I) (A : Mat I) (R V : E → Mat I) (N : E → Finset E) :=
  ∑ j, ∑ i ∈ N j, keepAt P₀ (exchange R V (first A R V)) i j

def combinedSecond (A : Mat I) (R V : E → Mat I) (N : E → Finset E) :=
  ∑ j, ∑ i ∈ N j, exchange R V (first A R V) i j

theorem Interaction.second_cost (h : Interaction A R V N Δ a b) (hk : Cover N)
    (hp : ∀ i, Cut (P₀ i)) (hc : ∀ i j, Commute (P₀ i) (P₀ j)) (ht : |t| ≤ 1) :
    Guard (t^2 • (combinedSecond A R V N - restricted P₀ A R V N))
      ((12*a*b*Δ*|t|) • defects P₀ +
        (Fintype.card E * (6*a*b*Δ*|t|^3)) • (1:Mat I)) := by
  refine Guard.expand ?_ (pay_sum hk h.degree h.nonneg h.size hp t)
  simp only [combinedSecond,restricted,← sum_sub_distrib,smul_sum]
  exact Guard.sum _ fun j _ => Guard.sum _ fun i _ => h.exchange_cost hp hc ht i j


end Circuit

end Exciton
