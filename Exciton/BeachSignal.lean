module

public import Exciton.BeachReach

/-! Derive the three inequalities from a smooth potential and a paired remote integration. -/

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

abbrev phaseRead (A : ι → ℝ) (Λ : ℝ) (x y : Point N) (V₀ : Wind N → ℂ) :=
  charged (electrode A Λ x y) V₀

set_option maxHeartbeats 600000 in
theorem Reach.signal (h : Reach A x y n S Z₁ l₀ l₁ F₁ F₂)
    (hr : TwoReadings z₁ z₂ f U₀ V₀) (hc : Controlled A x y z₁ z₂)
    (ha : Coeff A) (d : GaussianDomain A N Λ) (hΛ : 0 < Λ)
    (hp : PairedRun (tests A N) (Panel A S Z₁ l₀) LinearMap.id (cap l₀)
      (zone A S) (still A S) l₀ Q k₀ (payment (extent N+1)) (2*((extent N+1:ℕ):ℝ)))
    (hs : Schedule (fieldWeight F₁ F₂ n) (volts (electrode A Λ x y)) electricRate l₁
      (Boreas.gain 0 n) 2 (n+1))
    (hx : x ∉ S) (hy : y ∉ S)
    (hq : ∀ i, phasor (electrode A Λ x y) (Q i) = 1)
    (he : ∀ p, addFields Q k₀ (shell φ) (-p) = addFields Q k₀ (shell φ) p)
    (ht : Tame φ) (hm : MildField φ (1/15000)) (hf : Tame f) (hv : Continuous V₀) :
    ∃ r₀, Beacon (fieldWeight F₁ F₂ n) (Boreas.gain 0 n) (n+1) r₀ ∧
      SignalBound (whole A N) (· ∈ zone A S) r₀ (central A Λ Q k₀ (shell φ))
        (central A Λ Q k₀ (observed φ f))
        (central A Λ Q k₀ (observed φ (phaseRead A Λ x y V₀))) := by
  obtain ⟨g,H,hg,h₁,h₂⟩ := hr.start ht hm A
  have hb := remote_cost (extent N+1)
  obtain ⟨φ',g',H',hh,hu,A₁,hv',hw⟩ := hp φ g H _ hg hb
  have he' := h.correct hr hc hv' hh hb h₁ h₂
  have hn : ∀ p ∈ l₁, p ∈ zone A S := by
    intro p hp
    obtain ⟨u,rfl⟩ := patch_potential h.finish (List.mem_append.mpr (Or.inr hp))
    exact grad_zone A u S
  obtain ⟨r₀,hr₀,hs₀⟩ := hs.signal (hh.ready_path hb h.path).1
    ⟨h.finish.frame.suffix,hh.jet,by linarith only [hb],hh.quiet⟩ hb h.finish.frame hn hu he
    (electrode_blank ha h.start hx hy Λ) hq hv'.mean hv'.bounded hw (Boreas.gain_pos ..)
    hf.quiet hr.joint he'
  exact ⟨r₀,hr₀,d.signal h.finish ha hΛ ht ⟨_,_,hg.jet⟩ hf
    (charged_tame _ hr.joint hv) hs₀⟩

end Exciton.Boreas.Vortex
