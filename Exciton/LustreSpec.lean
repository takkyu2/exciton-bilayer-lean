module

public import Exciton.SpireSpec

/-! Positive charge branches shared by the angular density and every pair of block observables. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
variable {K ρ : ι → ℝ} {ε : ℝ} {L : ℕ} {W : (Point N → ℝ) → ℝ}


def LocalMark (ε : ℝ) (i : Point N) (p : (Point N → ℝ) → ℂ) :=
  (∀ t, ‖p t-1‖ ≤ ε) ∧ (∀ t u, p (fun j => t j+u) = p t) ∧
  (∀ t j, p (t+Pi.single j (2*Real.pi)) = p t) ∧
  ∀ t j u, ‖p (t+Pi.single j u)-p t‖ ≤
    ε * ((1/2:ℝ)^distance i j + 1/Fintype.card (Point N)) * |u|

def BranchWeights (a ε : ℝ) (H B : (Point N → ℝ) → ℝ) :=
  Gentle ε H ∧ BondLocal ε H ∧
  (∀ t u, B (fun j => t j+u) = B t) ∧ (∀ t j, B (t+Pi.single j (2*Real.pi)) = B t) ∧
  ∀ t, 0 < B t ∧ |B t - a * Real.exp (H t)| ≤ ε * (a * Real.exp (H t))

def JointAngles (P : ι → ℕ) (K ρ : ι → ℝ) (ε : ℝ) (W : (Point N → ℝ) → ℝ)
    (D : Point N → Point N → (Point N → ℝ) → ℝ) :=
  ∃ (n : ℕ) (_ : NeZero n) (a c : ℝ), 0 < a ∧ 0 < c ∧
  ∃ (H B : Fin n → (Point N → ℝ) → ℝ)
    (p q : Fin n → Point N → (Point N → ℝ) → ℂ)
    (T : Fin n → Point N → Point N → (Point N → ℝ) → ℂ),
    (∀ l, BranchWeights a ε (H l) (B l)) ∧
    (∀ l i, LocalMark ε i (p l i) ∧ LocalMark ε i (q l i)) ∧
    (∀ l i j t, ‖T l i j t-1‖ ≤ ε ∧
      ‖T l i j t - p l i t * q l j t‖ ≤ ε * ((1/2:ℝ)^distance i j + 1/Fintype.card (Point N))) ∧
    (ρ = 0 → ∀ l t, H l (-t) = H l t ∧ B l (-t) = B l t ∧
      (∀ i, p l i (-t) = star (p l i t) ∧ q l i (-t) = star (q l i t)) ∧
      ∀ i j, T l i j (-t) = star (T l i j t)) ∧
    (∀ t, W t = c * Real.exp (-spinCost P K ρ t) * ∑ l, B l t) ∧
    ∀ i j, i ≠ j → ∀ t,
      D i j t = (Complex.exp (((t i:ℂ) - t j) * Complex.I) *
        ((∑ l, (B l t:ℂ) * T l i j t) / ∑ l, (B l t:ℂ))).re


end Torus

end Exciton
