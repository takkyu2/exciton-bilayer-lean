module

public import Exciton.BeachClear

/-! Obtain the central signal uniformly on all admissible backgrounds. -/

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

variable {c₀ : I → Point N} {d₀ : I → ℕ} {Y₀ : Set (Point N)}
    {V : I → Label → Wind N} {f₀ : I → Label → ℝ}

set_option maxHeartbeats 600000 in
theorem distant_signal [DecidableEq I] (h : Waves A a c₀ d₀ V) (h₀ : ∀ i, 20 ≤ d₀ i)
    (ho : Outlying c₀ d₀ {x,y}) (hs : Symmetric V f₀)
    (hd : Fintype.card ι = 2) (hw : regular N) (hb : broad N)
    (d : GaussianDomain A N Λ) (hΛ : 0 < Λ) (hl : 2*π/Λ ≤ electricRate/10^59)
    (hq : ∀ i, phasor (electrode A Λ x y) (Bath.total V i) = 1)
    (hr : TwoReadings z₁ z₂ f U₀ V₀) (hc : Controlled A x y z₁ z₂)
    (ht : Tame φ) (hm : MildField φ (1/15000)) (he : ∀ p, φ (-p) = φ p)
    (hf : Tame f) (hv : Continuous V₀) :
    ∃ r₀ F₁ F₂ S, Outlook A a x y (scaleRank (distance x y)) r₀ F₁ F₂ S ∧
      SignalBound (whole A N) (Admissible A c₀ d₀) r₀
        (central A Λ (Bath.total V) (Bath.total f₀) (shell φ))
        (central A Λ (Bath.total V) (Bath.total f₀) (observed φ f))
        (central A Λ (Bath.total V) (Bath.total f₀) (observed φ (phaseRead A Λ x y V₀))) := by
  have hx : x ∈ ({x,y} : Set (Point N)) := by simp
  have hy : y ∈ ({x,y} : Set (Point N)) := by simp
  obtain ⟨S,Z₁,π₀,l,hs₁,ht₁,hp,ha,hb₁⟩ := h.transfer h₀ ho f₀ (remote_done ho hx)
  have hu := hs₁.twin ht₁ ho hx hy
  have hg := ht₁.rings hx hy
  have hv₁ := electrode_voltage hd hw h.coef hΛ hl x y
  obtain ⟨b,hb₂,hb₃,hb₄⟩ := hv₁.finish hg hp
  have hh : Reach A x y (scaleRank (distance x y)) S Z₁ l b (masks π₀ x) (masks π₀ y) :=
    ⟨hg,hu,hp,hb₂,hg.path (hv₁.radius a) h.coef (hu _) hb₃,rank_mono (distance_sum x y),
      remote_buffer ho hx hy hs₁⟩
  obtain ⟨r₀,hr₀,hc₀⟩ := hh.signal hr hc h.coef d hΛ hb₁ hb₄ (remote_off ho hx hs₁)
    (remote_off ho hy hs₁) hq (fields_even hs he) ht hm hf hv
  exact ⟨r₀,_,_,S,⟨hg,hd,hb,hv₁.radius a,h.coef,hr₀⟩,
    fun p hv => hc₀.decay p (ha p hv),hc₀.start,fun p hv => hc₀.shift p (ha p hv)⟩

end Exciton.Boreas.Vortex
