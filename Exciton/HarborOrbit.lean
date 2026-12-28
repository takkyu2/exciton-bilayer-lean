module

public import Exciton.HarborLift

/-! All fields queried by the remote mass and by the complete orbit have physical angular representatives. -/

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

theorem Suite.farLifts (hs : Suite A Λ a F c e)
    (σ : Remote c (genAt F) x y → Label) :
    ∃ v, Vortex.lifts A Λ v (Bath.total (outV A Λ c e x y) σ) := by
  let r := fun i : Remote c (genAt F) x y => signed (packAt F i.val).val (σ i)
  refine ⟨∑ i, r i,Vortex.lifts.sum univ r _ (fun i => ?_)⟩
  exact (show Vortex.lifts A Λ (packAt F i.val).val
    (lift A Λ (e i.val) (packAt F i.val).val.2) from ⟨_,hs.integer i.val,rfl⟩).signed (σ i)

theorem Tuning.full_congr (h : Tuning Q₁ A D R Λ)
    (he : ∀ p : Wind N, ∀ u, Wound (radianMap N Q₁ p) u → f p = g p) (L : List (Packet N)) :
    combined A Λ L f 0 = combined A Λ L g 0 := by
  suffices orbitTest A Λ f 0 = orbitTest A Λ g 0 by rw [combined,combined,this]
  funext r
  by_cases hl : legal r.1
  · simp only [orbitTest,hl,ite_true,orbital]
    refine tsum_congr fun k => ?_
    rw [anchored,anchored]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    obtain ⟨u,hu⟩ := h.wrap (representative r.1) r.2 k t
    exact he _ _ hu
  simp [orbitTest,hl]

theorem Tuning.far_le (h : Tuning Q₁ A D R Λ) (d : GaussianDomain A N Λ)
    (hs : Suite A Λ a F c e) (hf : Dominated f) (hg : Dominated g)
    (he : ∀ p : Wind N, ∀ u, Wound (radianMap N Q₁ p) u → α * f p ≤ g p) (x y : Point N) :
    α * remoteCenter A Λ c e x y f 0 ≤ remoteCenter A Λ c e x y g 0 := by
  unfold remoteCenter remoteAt central
  rw [mul_sum]
  refine sum_le_sum fun σ _ => ?_
  rw [mul_left_comm,zero_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [anchored,anchored,← integral_const_mul]
  refine integral_mono ((d.integrable hf _).const_mul α) (d.integrable hg _) fun t => ?_
  obtain ⟨_,hv⟩ := hs.farLifts σ
  obtain ⟨_,hu⟩ := h.lifted hv t
  exact he _ _ hu

end Exciton.Boreas.Vortex
