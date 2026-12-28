module

public import Exciton.BeachSupport

/-! Sufficient hypotheses solely in the edge angle variables. -/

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

structure AngleReadings (x y : Point N) (g : (Edge N → ℝ) → ℝ)
    (U V : (Edge N → ℝ) → ℂ) : Prop where
  size : ∀ b, g b ∈ Set.Icc (0:ℝ) (3/2)
  real : SlopeControl (diluted N) g
  left : SlopeControl (haze x y) (fun b => (U b).re)
  right : SlopeControl (haze x y) (fun b => (U b).im)
  small : ∀ b, ‖U b - 1‖ ≤ 1/2000
  joint : Continuous V
  close : ∀ b, ‖V b - U b*(g b:ℂ)‖ ≤ 1/(10^14*√(sizeR N))

theorem AngleReadings.read (h : AngleReadings x y g₀ U₁ V₁) (hd : Fintype.card ι = 2)
    (hw : regular N) (hb : broad N) (h₀ : ∀ i, 10^21 ≤ (Q₀ i).depth) :
    RoughReadings (uniformSource N) (pointSource x y) (g₀ ∘ radianMap N Q₀)
      (U₁ ∘ radianMap N Q₀) (V₁ ∘ radianMap N Q₀) := by
  obtain ⟨i,_,_⟩ := axes (le_of_eq hd.symm)
  exact ⟨fun _ => h.size _,h.real.read (diluted_support hd) h₀,
    h.left.read (haze_support hd _ _) h₀,h.right.read (haze_support hd _ _) h₀,fun _ => h.small _,
    h.joint.comp (radianMap N Q₀).continuous_of_finiteDimensional,
    fun _ => (h.close _).trans (error_room N hb hw i)⟩

end Exciton.Boreas.Vortex
