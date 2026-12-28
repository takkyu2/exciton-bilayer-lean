module

public import Exciton.BeachFar

/-! Pass from the smoothed electric readings to a bound on a complete branch. -/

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

abbrev expense (x y : Point N) := 2 * upkeep^(scaleRank (distance x y)+1)

set_option maxHeartbeats 600000 in
theorem Ready.charged_smooth (h : Ready B D R F L) (hd : Fintype.card ι = 2)
    (hw : regular N) (hb : broad N) (hc : Cold B D R Λ) (hs : Suite A Λ a F c e)
    (hl : 2*π/Λ ≤ electricRate/10^59)
    (hr : TwoReadings z₁ z₂ f U₀ V₀) (hz : Controlled A x y z₁ z₂)
    (ht : Tame φ) (hm : MildField φ (1/15000)) (he : ∀ p, φ (-p) = φ p)
    (hf : Tame f) (hv : Continuous V₀)
    (hmass : 3/4 * remoteCenter A Λ c e x y (shell φ) 0 ≤
      remoteCenter A Λ c e x y (observed φ f) 0) :
    combined A Λ (L++F.map Prod.snd) (shell φ) 0 ≤ expense x y *
      combined A Λ (L++F.map Prod.snd) (observed φ (phaseRead A Λ x y V₀)) 0 := by
  have hx : Waves A a (farMap c (genAt F) x y c) (farMap c (genAt F) x y (genAt F))
      (outV A Λ c e x y) :=
    hs.waves.sectionOf (fun i : Remote c (genAt F) x y => i.val) Subtype.val_injective
  have hy : Symmetric (outV A Λ c e x y) (outFee c x y) := by
    obtain ⟨t,ht,hu⟩ := symmetric_shifts A Λ F e
    exact ⟨fun i => t i.val,fun i => ht i.val,fun i => hu i.val⟩
  have h₀ (i : Remote c (genAt F) x y) : 20 ≤ genAt F i.val :=
    le_trans (by decide) (time_room (h.frozen.stage hc i.val).1)
  let d := hs.domain hc hb
  obtain ⟨r₀,F₁,F₂,S,hu,hv'⟩ := distant_signal hx h₀ (farMap_away c (genAt F) x y) hy
    hd hw hb d hc.positive hl (hs.remote_one hd hw hc.positive x y) hr hz ht hm he hf hv
  obtain ⟨J,hJ,⟨T⟩⟩ := h.tail
  exact d.branch h hc hs T hu ht (charged_tame _ hr.joint hv) hv' hmass

end Exciton.Boreas.Vortex
