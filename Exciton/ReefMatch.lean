module

public import Exciton.ReefCones

/-! The extension dominates the exact correction and its excess stays below the allowed error. -/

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
variable {G : (Point N → ℝ) → ℝ} {T : ℝ}

theorem extendMass_lower (h : ∀ t, G t ≤ 3/2) (hr : Wound r₁ u) :
    G u ≤ extendMass G r₁ := by
  refine le_csSup ⟨_,cones_upper h r₁⟩ (Or.inr ⟨r₁,u,hr,?_⟩)
  rw [discrepancy_self,sub_zero]

theorem extendMass_near (h : ∀ t, G t ≤ 3/2) (hp : ∀ t, 0 ≤ G t)
    (ht : 0 ≤ T) (hr : Wound r₁ u)
    (hb : ∀ b v, Wound b v → |G v - G u| ≤ discrepancy b r₁ + T) :
    |extendMass G r₁ - G u| ≤ T := by
  rw [abs_of_nonneg (sub_nonneg.mpr (extendMass_lower h hr)),sub_le_iff_le_add]
  refine csSup_le ⟨_,cones_zero G r₁⟩ ?_
  rintro a (rfl|⟨e,t,he,rfl⟩)
  · exact add_nonneg ht (hp _)
  linarith only [(abs_le.mp (hb e t he)).2]

theorem SlopeControl.continuous (h : SlopeControl u g₀) : Continuous g₀ := by
  rw [continuous_iff_continuousAt]
  intro b
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have hc : Continuous (fun d : Edge N → ℝ => ∑ e, u e.1 * |d e - b e|) := by fun_prop
  have ht := hc.tendsto b
  simp only [sub_self,abs_zero,mul_zero,sum_const_zero] at ht
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (Eventually.of_forall fun d => by rw [Real.dist_eq]; exact h d b) ht

end Exciton.Boreas.Vortex
