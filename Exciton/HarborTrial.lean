module

public import Exciton.ShoalClip
public import Exciton.ReefMatch
public import Exciton.FloeExtend

/-! Specify exact values on physical edges and continuous controlled extensions for trial heights. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Glaze MeasureTheory Filter Topology Real
variable {A : ι → ℝ} {Λ D R α β γ ε : ℝ} {φ ψ f g : Wind N → ℝ}
    {p w : Wind N} {l₀ : List (Wind N)} {B : ℕ}

variable {F : List (ℕ × Packet N)} {L : List (Packet N)}
    {a : ι} {c : Row F → Point N} {e : Row F → Edges N} {J : Type} [Fintype J]

variable {z₁ z₂ : Wind N} {U₀ V₀ : Wind N → ℂ} {F₁ F₂ : ℕ → Finset (Point N)}
    {Z₁ : Set (Point N × ℕ)} {S : Finset (Point N)} {l₁ : List (Wind N)}
    {I : Type} [Fintype I] {Q : I → Wind N} {k₀ : I → ℝ}
    {G₁ : Wind N → Wind N} {H₁ : Wind N → Wind N →ₗ[ℝ] Wind N}

variable {u v : Point N → ℝ} {Q₀ : ι → Arc}
    {g₀ : (Edge N → ℝ) → ℝ} {U₁ V₁ : (Edge N → ℝ) → ℂ}
    {r₁ r₂ : Edge N → ℝ}

open Torus.Trails
variable {Q₁ : ι → Arc} {b₀ : Edges N} {z₀ : Lines N} {b₁ : Point N → ι → ℝ}
    {v₀ : Raw N} {k₁ : ι → ℤ}

variable {G : ℂ → (Point N → ℝ) → ℝ} {H : (Edge N → ℝ) → ℝ}
    {χ : (Point N → ℝ) → ℂ} {ξ η : ℝ} {K₀ : Edge N → Edge N → ℝ} {Z : Wind N → ℂ}
    {d₀ : ℝ} {b : Knots.Basin (spread G) K₀ (sizeR N) d₀}

structure Trial (x y : Point N) (G : ℂ → (Point N → ℝ) → ℝ)
    (H : (Edge N → ℝ) → ℝ) (χ : (Point N → ℝ) → ℂ) (ξ : ℝ)
    (g : (Edge N → ℝ) → ℝ) (U V : (Edge N → ℝ) → ℂ) : Prop where
  bounds : AngleReadings x y g U V
  mass : ∀ A t, Wound A t → 99/100 * exp (H A) ≤ exp (spread G ξ A) * g A
  value : ∀ A t, Wound A t →
    (exp (spread G ξ A):ℂ) * V A = (exp (H A):ℂ) * χ t

structure Transmission (x y : Point N) (G : ℂ → (Point N → ℝ) → ℝ)
    (H : (Edge N → ℝ) → ℝ) (χ : (Point N → ℝ) → ℂ) : Prop where
  bound : ∀ t, ‖χ t‖ ≤ 4
  trial : ∀ ξ : ℝ, |ξ| ≤ 1/4 → ∃ g U V, Trial x y G H χ ξ g U V

structure Carried (Q₁ : ι → Arc) (χ : (Point N → ℝ) → ℂ) (Z : Wind N → ℂ) : Prop where
  cont : Continuous Z
  bound : ∀ p, ‖Z p‖ ≤ 4
  value : ∀ p t, Wound (radianMap N Q₁ p) t → Z p = χ t

end Exciton.Boreas.Vortex
