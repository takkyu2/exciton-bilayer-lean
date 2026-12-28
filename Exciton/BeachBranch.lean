module

public import Exciton.BeachMass

/-! The full signed branch comparison under finite difference bounds. -/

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

abbrev branchFactor (x y : Point N) := 101/100 * expense x y

set_option maxHeartbeats 600000 in
theorem Ready.charged_rough (h : Ready B D R F L) (hd : Fintype.card ι = 2)
    (hw : regular N) (hb : broad N) (hc : Cold B D R Λ) (hs : Suite A Λ a F c e)
    (hl : 2*π/Λ ≤ electricRate/10^59)
    (hr : RoughReadings z₁ z₂ f U₀ V₀) (hz : Controlled A x y z₁ z₂)
    (ht : Tame φ) (hm : Rectangles φ (1/15000)) (he : ∀ p, φ (-p) = φ p)
    (hmass : 9/10 * remoteCenter A Λ c e x y (shell φ) 0 ≤
      remoteCenter A Λ c e x y (observed φ f) 0) :
    combined A Λ (L++F.map Prod.snd) (shell φ) 0 ≤ branchFactor x y *
      combined A Λ (L++F.map Prod.snd) (observed φ (phaseRead A Λ x y V₀)) 0 := by
  let d := hs.domain hc hb
  obtain ⟨M,hM⟩ := ht.2
  obtain ⟨b,hb'⟩ := blur_close (hm.uniform (by norm_num) hM) (grain_pos N)
  have h₁ := (hm.blur ht.1 b).mild (blur_smooth b ht.1) (by norm_num)
  obtain ⟨g,U,hg,hfg,hg'⟩ := hr.fit ht (ht.blur b) hb'
  have h₂ := h.charged_smooth hd hw hb hc hs hl hg' hz (ht.blur b) h₁ (blur_even b he)
    hg (hr.modify ht (ht.blur b) hb').1
    (d.keep_mass ht (ht.blur b) hr.tame hg (fun p => (hr.size p).1) hfg hb' hmass)
  rw [reweight_eq] at h₂
  rw [branchFactor,mul_assoc]
  exact (d.full_le ht.envelope (ht.blur b).envelope (grain_upper hb') _).trans
    (mul_le_mul_of_nonneg_left h₂ (by norm_num))

end Exciton.Boreas.Vortex
