module

public import Exciton.MatchSpec

/-! Cubic long-range order and a rational insulating counterexample at the very same parameters. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]


def CubicWindow (P : ι → ℕ) [∀ i, NeZero (P i)] (w : Edge P → ℝ)
    (U v ω δ B b c : ℝ) :=
  ∃ l₀ : ℕ, ∀ l ≥ l₀, ∀ [NeZero l], Even l →
    let V := Fintype.card (Box P (fun _ => l))
    ∀ m ≤ V, |2*(m:ℝ)-V| ∈ Set.Icc (δ*V) ((1-2*ω)*V) →
      OrderedBox P w U v B b c l m

def CommonOrder (P : ι → ℕ) [∀ i, NeZero (P i)] (w : Edge P → ℝ)
    (a : ι) (p q : ℕ) [NeZero q] (U v B b c : ℝ) :=
  ∃ l₀ : ℕ, ∀ l ≥ l₀, ∀ [NeZero l],
    let S := fun i => P i * (2*q*l)
    let V := Fintype.card (Point S)
    ∃ m, m*q = V*p ∧ 0 < m ∧ m < V ∧ Dark a p q U v l S m ∧
      OrderedBox P w U v B b c (2*q*l) m

end Torus


open Torus

def CubicOrder : Prop :=
  ∀ ω δ B : ℝ, 0 < ω → ω ≤ 1/2 → 0 < δ → 1 < B →
  ∀ p q : ℕ, ∀ [NeZero q], 0 < p → p < q → 2*p ≠ q →
  ∃ (ι : Type) (_ : DecidableEq ι) (_ : Fintype ι), Fintype.card ι = 3 ∧
  ∃ (a : ι) (P : ι → ℕ) (_ : ∀ i, NeZero (P i)) (b Δ : ℝ), 1 ≤ b ∧ 0 < Δ ∧
    Δ ≤ Cold.scale ∧ ∀ U : ℝ, 0 < U → U ≤ Δ →
    ∃ u : ℝ, 0 < u ∧ u ≤ insulatorCutoff q ∧ ∀ v : ℝ, 0 < v → v ≤ u →
    ∃ (w : Edge P → ℝ) (c : ℝ), TwoValues w 2 v ∧ Dispersive w ∧ 0 < c ∧
      CubicWindow P w U v ω δ B b c ∧ CommonOrder P w a p q U v B b c

end Exciton
