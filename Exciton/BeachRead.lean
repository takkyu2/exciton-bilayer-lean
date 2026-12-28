module

public import Exciton.CoveRate
public import Exciton.MicaStart
public import Exciton.PearlBlend
public import Exciton.FlintTransfer
public import Exciton.TwinPanel

/-! Separate the spatial and analytic hypotheses on the two normalized corrections. -/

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

abbrev extent (N : ι → ℕ) := scaleRank (∑ i, N i)

def Beyond (x y : Point N) (S : Finset (Point N)) :=
  ∀ z ∈ S, 1 < distance x z ∧ 1 < distance y z

def Controlled (A : ι → ℝ) (x y : Point N) (z₁ z₂ : Wind N) :=
  z₁ ∈ still A univ ∧ (∀ S, Beyond x y S → z₂ ∈ still A S) ∧
  ∀ S F₁ F₂, Rings S x y F₁ F₂ → ∀ n, n ≤ extent N →
    ‖weight (twinWeight F₁ F₂ n) z₁‖ ≤ 1000 ∧
    ‖weight (fun z => (twinWeight F₁ F₂ n z)⁻¹) z₂‖ ≤ signalError n

structure TwoReadings (z₁ z₂ : Wind N) (f : Wind N → ℝ) (U₀ V₀ : Wind N → ℂ) : Prop where
  size : ∀ p, |f p| ≤ 2
  real : LocalReading z₁ f
  left : LocalReading z₂ (fun p => (U₀ p).re)
  right : LocalReading z₂ (fun p => (U₀ p).im)
  small : ∀ p, ‖U₀ p - 1‖ ≤ electricSlack
  joint : Quiet V₀
  close : ∀ p, ‖V₀ p - U₀ p*(f p:ℂ)‖ ≤ signalError (extent N)

theorem TwoReadings.start (hr : TwoReadings z₁ z₂ f U₀ V₀) (ht : Tame φ)
    (hm : MildField φ (1/15000)) (A : ι → ℝ) :
    ∃ g H, Base (tests A N) φ g H (1/12500) ∧
      Recorded (tests A N) H (1/12500) z₁ 2 f ∧ Paint (tests A N) H (1/12500) z₂ U₀ := by
  obtain ⟨_,K,hk⟩ := ht
  obtain ⟨g,H,hg,h₀⟩ := hm.begin_read hk A
  have he (p) : ‖U₀ p‖ ≤ 2 := by
    have hh := norm_sub_norm_le (U₀ p) 1
    rw [norm_one] at hh
    have hp := hr.small p
    unfold electricSlack at hp
    linarith only [hp,hh]
  exact ⟨g,H,hg,h₀ _ _ _ hr.size hr.real,
    h₀ _ _ _ (fun p => (Complex.abs_re_le_norm _).trans (he p)) hr.left,
    h₀ _ _ _ (fun p => (Complex.abs_im_le_norm _).trans (he p)) hr.right⟩

end Exciton.Boreas.Vortex
