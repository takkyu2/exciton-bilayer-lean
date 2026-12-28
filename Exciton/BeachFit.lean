module

public import Exciton.BeachModify

/-! Smooth the global reading from above and the two local columns independently. -/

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

theorem RoughReadings.fit (h : RoughReadings z₁ z₂ f U₀ V₀) (hφ : Tame φ) (hψ : Tame ψ)
    (he : ∀ p, |ψ p-φ p| ≤ grainSize N) :
    ∃ g U, Tame g ∧ (∀ p, f p ≤ g p) ∧ TwoReadings z₁ z₂ g U (reweight φ ψ V₀) := by
  have ht := h.modify hφ hψ he
  have hh := grain_pos N
  obtain ⟨g,hg,hr,hs⟩ := h.real.above h.tame hh
  obtain ⟨u,_,hu,h₁⟩ := h.left.approx ⟨h.left.uniform.continuous,2,fun x =>
    (Complex.abs_re_le_norm _).trans (h.bound x).1⟩ hh
  obtain ⟨v,_,hv,h₂⟩ := h.right.approx ⟨h.right.uniform.continuous,2,fun x =>
    (Complex.abs_im_le_norm _).trans (h.bound x).1⟩ hh
  let U : Wind N → ℂ := fun p => ⟨u p,v p⟩
  have hc (p) : ‖U p-U₀ p‖ ≤ 2*grainSize N := by
    rw [two_mul]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (h₁ p) (h₂ p))
  have hx (p) : |g p| ≤ 2 := by
    rw [abs_of_nonneg ((h.size p).1.trans (hs p).1)]
    linarith only [(h.size p).2,(abs_le.mp (hs p).2).2,grain_le N]
  refine ⟨g,U,hg,fun p => (hs p).1,hx,hr,hu,hv,fun p => ?_,ht.2.1,fun p => ?_⟩
  · apply (norm_sub_le_norm_sub_add_norm_sub _ (U₀ p) _).trans
    unfold electricSlack
    linarith only [hc p,h.small p,grain_le N]
  have h₃ : ‖U₀ p*(f p:ℂ) - U p*(g p:ℂ)‖ ≤ 8*grainSize N := by
    rw [show U₀ p*(f p:ℂ) - U p*(g p:ℂ) =
      U₀ p*((f p:ℂ)-g p) - (U p-U₀ p)*(g p:ℂ) by ring]
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_comm]
    have hh₁ := mul_le_mul (h.bound p).1 (hs p).2 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
    have hh₂ := mul_le_mul (hc p) (hx p) (abs_nonneg _) (by positivity)
    linarith only [hh₁,hh₂]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (V₀ p) _).trans ?_
  refine (add_le_add (ht.2.2 p) ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (h.close p) h₃))).trans ?_
  unfold grainSize
  linarith only [signalError_pos (extent N)]

end Exciton.Boreas.Vortex
