module

public import Exciton.LocatorLine
public import Exciton.TideUniform

/-! A uniform one-angle estimate with both physical number constraints retained. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

open Grove Grove.Fan
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {t v : ℤ} {x y : Wood d s r}

open Torus
variable {i₀ i₁ : Axis d}

variable {c c' : Full d s r} {a₀ a₁ : Cell d s r}

open Magnet Cold Embed Spread
variable {U w : ℝ} {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
  {e f : Duo d s r} {l : Lone d s r}

variable {m n : Twig d s r} {j₁' : Plot d s r}

variable {i₂ : Axis d}

open Fermi Virtual

variable {N : Axis d → ℕ} [∀ i, NeZero (N i)] {o o' o₀ o₁ : Point N}
    {l' : Lone d s r}

variable {v₀ v₁ : Channel s r N} {z₀ z₁ : SmallEdge d s r}
    {a₂ a₃ : Place s r N}

open Coupled
variable {i₃ i₄ : Rack d s r} {σ τ : Board s r N}

variable (h : Wide s r) (hu : 0 < U) (hw : 0 < w)

open Desk
variable (hN : ∀ i, 3 ≤ N i) (ρ : Axis d → ℝ)

variable {a₄ F : ℝ} {ζ : ℂ}

open scoped Kronecker ComplexConjugate ComplexOrder
variable {κ : ℝ}

open Layout Thermal Ribbon Expansion
variable {δ : BayPair h hu hw N → ℝ} {z z' : ℂ} {β τ₀ a : ℝ}
  {S R : Finset (Place s r N)} {I : Finset (BayPair h hu hw N)}
  {M : Mat (Fock (Sites s r N))} {J : Mat (Fock (Sites s r N) × Board s r N)}

open Partitioned Clockwork Filter Topology
variable {Q Q' B B' : Finset (Point N)} {n₀ : ℕ} {l₀ : List (Event N)}
    {θ : Point N → ℂ} {C : Point N → Option Letter}

open Reservoir
variable {ω b₀ b₁ δ₀ y K ε η γ v : ℝ}
def localTest (ρ : Axis d → ℝ) (β v κ : ℝ) (p : ℕ) (θ : Point N → ℂ)
    (a F γ : ℝ) :=
  let R := microSector h hu hw ρ β v κ p
  let X := fun t : Point N → ℂ =>
    landscape h hu hw ρ κ (Tide.copyAngle s r t) a (tiltIndex hu hw d s r a F)
  ∀ φ : Point N → ℂ, (∀ o, |(φ o).im| ≤ 1) → ∀ i, (∀ o, o ≠ i → θ o = φ o) →
    ∀ C : Point N → Option Letter, clear C → ∀ j k, (∀ o, o ≠ j → o ≠ k → C o = none) →
      ‖R φ C / R θ (noneAt N) / (labelValue hu hw C (Tide.copyAngle s r φ) a F *
        Complex.exp (X φ - X θ)) - 1‖ ≤ 32848*γ

def LocalWindow (d : Bool) (h : Wide s r) {U w : ℝ} (hu : 0 < U) (hw : 0 < w)
    (ω b₀ b₁ δ γ u : ℝ) :=
  ∀ a ∈ Set.Icc b₀ b₁, ∀ y ∈ Set.Icc δ (1-2*ω), ∃ F ∈ Set.Icc 0 (hot ω),
    centeredFor hu hw d s r a F y ∧
    (motif d).Coefficients s r hw hu a F ∧ 0 < (motif d).transverse s r hw hu a F ∧
    (motif d).transverse s r hw hu a F * Fan.count (Arm d) r ≤ 4 ∧
    ∀ (N : Axis d → ℕ) [∀ i, NeZero (N i)], (∀ i, 3 ≤ N i) → (∀ i, Even (side s r i * N i)) →
      roomSize d s r ≤ γ*Fintype.card (Point N) →
      ∀ (v β : ℝ), 0 < v → v ≤ u → β*v^2 = a*U →
      ∀ p : ℕ, (p:ℝ) = (1+y)*Fintype.card (Sites s r N)/2 →
      ∀ ρ : Axis d → ℝ,
      (∃ (δ' : BayPair h hu hw N → ℝ) (K ε η : ℝ),
        (Tide.Settings (h:=h) (hu:=hu) (hw:=hw) (N:=N) ⟨ρ,δ',β,v,a,F,p⟩ K ε η γ) ∧
        128*(1+Real.pi*spanR d s r a F) ≤ γ*Fintype.card (Point N)) ∧
      ∀ θ : Point N → ℂ, (∀ i, (θ i).im = 0) →
        angularTest h hu hw ρ β v ((motif d).transverse s r hw hu a F) p θ a F γ ∧
        localTest h hu hw ρ β v ((motif d).transverse s r hw hu a F) p θ a F γ

theorem local_range (hω : 0 < ω) (hb : 1 ≤ b₀) (hδ : 0 < δ₀) (he : 0 < ε)
    (hfine : 4*γ ≤ 1/1000000) (hf : IntervalFit d h hu hw ω b₀ b₁ δ₀ ε η γ) :
    ∃ u : ℝ, 0 < u ∧ u < w ∧ LocalWindow d h hu hw ω b₀ b₁ δ₀ γ u := by
  obtain ⟨hp,hg,hη,hs,hfit⟩ := hf
  obtain ⟨u,hu',hc⟩ := Scene.common (h:=h) (hu:=hu) (hw:=hw) d
    (zero_lt_one.trans_le hb) b₁ (hot ω) hη (by linarith)
  refine ⟨min u (w/2),lt_min hu' (half_pos hw),
    lt_of_le_of_lt (min_le_right ..) (half_lt_self hw),?_⟩
  intro a ha y hy
  obtain ⟨F,hF,ht,hf,hW⟩ := hfit a ha y hy
  refine ⟨F,hF,ht,hf.base.rates,hf.base.field.1.scale,hf.base.field.1.norm_width.2,?_⟩
  intro N inst hN hV hn v β hv hv' hβ p hm ρ
  obtain ⟨δ,hd⟩ := sign_choice h hu hw hN hV
  let P : Tide h hu hw N := ⟨ρ,δ,β,v,a,F,p⟩
  have hu'' : |v| ≤ u := by rw [abs_of_pos hv]; exact hv'.trans (min_le_left ..)
  have hs' : P.Settings (widthCost s b₁ ω) ε η γ :=
    ⟨hd,hβ,hf,hs,hp,hg,⟨b₀,b₁,hot ω,u,y,hc,ha,hF,hu'',ht,hδ.le.trans hy.1,
      by linarith [hy.2],hm⟩⟩
  refine ⟨⟨δ,_,ε,η,hs',hW.trans hn⟩,?_⟩
  intro θ hr
  refine ⟨hs'.canonical hN (hW.trans hn) hr,?_⟩
  intro φ ht' i ha' C hc' j k hq
  exact hs'.perturbed hN (hW.trans hn) hfine hr ht' hc' i j k ha' hq

theorem local_window (d : Bool) (hw : 0 < w) (hω : 0 < ω) (ho : ω ≤ 1/2)
    (hs : 8 ≤ s) (hs' : 1352 * Reservoir.hot ω ≤ s) (hb : 1 ≤ b₀) (hb' : b₀ ≤ b₁)
    (hδ : 0 < δ₀) (hγ : 0 < γ) (hg : 4*γ ≤ 1/1000000) :
    ∀ᶠ r : ℕ in atTop, ∀ [NeZero r], ∃ Δ : ℝ, 0 < Δ ∧
    ∀ U : ℝ, ∀ hu : 0 < U, U ≤ Δ →
      (∃ u : ℝ, 0 < u ∧ u < w ∧ LocalWindow d (wide hs r) hu hw ω b₀ b₁ δ₀ γ u) ∧
      Tile.ExchangeWindow (side (d:=d) s r) (motifHop (wide hs r) w) U ω ∧
      ∀ v, 0 < v → v < w → TwoValues (motifHop (d:=d) (wide hs r) w v) w v := by
  obtain ⟨ε,η,he,_,hf⟩ := interval_fit d hw hω ho hs hs' hb hb' hδ hγ (by linarith)
  filter_upwards [hf] with r hr inst
  obtain ⟨Δ,hΔ,ht⟩ := hr
  refine ⟨Δ,hΔ,fun U hu hU => ?_⟩
  obtain ⟨hf',hw'⟩ := ht U hu hU
  exact ⟨local_range (wide hs r) hu hw hω hb hδ he hg hf',hw'⟩

end Atlas

end Exciton
