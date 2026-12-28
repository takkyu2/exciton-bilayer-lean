module

public import Exciton.HarborBound
public import Exciton.CoveStable

/-! Reduce each two-dimensional signed branch to one fixed, canonical charged observable. -/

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

variable {K : ι → ℝ} {M : List (Packet N)} {φ₀ : Wind N → ℝ}
    {Φ : ℝ → Wind N → ℝ} {C₀ : ℝ → ℝ}

set_option maxHeartbeats 1000000 in
theorem Ready.transmit (d : CoolingData K) (h : Ready d.stop d.D d.R F L)
    (hd : Fintype.card ι = 2) (hw : regular N) (hb : broad N)
    (hc : Centered G α) (hr : Transmission x y G b.low χ) (hz : Carried d.arcs χ Z) :
    combined d.axes d.Λ (L++F.map Prod.snd) (shell (lowFee b d.arcs)) 0 ≤ branchFactor x y *
      combined d.axes d.Λ (L++F.map Prod.snd)
        (observed (lowFee b d.arcs) (phaseRead d.axes d.Λ x y Z)) 0 := by
  obtain ⟨a,_,_⟩ := axes hd.ge
  obtain ⟨c,e,hs⟩ := h.suite hd.ge d.ratios d.low hw a
  have hD := hs.domain d.low hb
  have hE := hc.extend b d.room
  obtain ⟨ξ,hx,hm⟩ := hE.farCommon hD d.low.positive hs x y
  obtain ⟨g,U,V,ht⟩ := hr.trial ξ (Saddle.small hx)
  have hu := ht.bounds.read hd hw hb d.room
  have hφ := hE.window ξ hx
  have hm' := d.tuned.far_le hD hs hE.least.envelope (hφ.mark hu.tame)
    (α:=99/100) (fun _ _ hp => ht.enough hp) x y
  have hm₀ : 0 < remoteCenter d.axes d.Λ c e x y (shell (lowFee b d.arcs)) 0 :=
    hD.central_pos hE.least _
  have hh := h.charged_rough hd hw hb d.low hs (d.weak_source a) hu (sources hd hw hb _ x y)
    hφ (hc.fixed_strong d.room (Saddle.small hx)) (hE.even _ hx)
    (by unfold leakage at hm; linarith only [hm,hm',hm₀])
  rw [ht.charged hz d.tuned] at hh
  exact (hD.full_le hE.least.envelope hφ.envelope (hE.below hx) 0).trans
    ((one_mul _).le.trans hh)

end Exciton.Boreas.Vortex
