module

public import Exciton.PearlAnchor

/-! The same positive Jacobian for the blank, global reading and signed charged reading. -/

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

variable {r₀ h₀ t₀ : Wind N → ℝ} {Q : Wind N →ₗ[ℝ] ℝ} {U₀ V₀ : Wind N → ℂ}
    {M K : ℝ} {I : Type} [Fintype I] {v : I → Wind N} {b : I → ℝ}

theorem GaussianDomain.signed_fields (d : GaussianDomain A N Λ) (hl : Patch A univ l₀)
    (ha : Coeff A) (hΛ : 0 < Λ) (hf : Tame φ) (hj : ∃ g H, Jet φ g H (1/12500))
    (v : I → Wind N) (b : I → ℝ) :
    ∃ K : ℝ, 0 < K ∧
      (∀ p, pool l₀ (addFields v b (shell φ)) p = K * central A Λ v b (shell φ) p) ∧
      ∀ r, Tame r → ∀ p, pool l₀ (addFields v b (observed φ r)) p =
        K * central A Λ v b (observed φ r) p := by
  obtain ⟨K,hK,hm⟩ := common_integral hl ha hΛ
  have hw {r : Wind N → ℝ} (hr : Tame r) := d.signed_anchor hl hf hj hm hr
  obtain ⟨g,H,hj⟩ := hj
  refine ⟨K,hK,fun p => ?_,fun r hr p => ?_⟩
  · have hh := (hl.frame.resolve hj (by norm_num)).1
    rw [(hh.fields v b).2,addFields,central,mul_sum]
    exact sum_congr rfl fun i _ => by rw [hm _ hh hf.envelope.1.measurable
      (fun _ => (shell_pos ..).le),mul_left_comm]
  have hh : Admits l₀ (observed φ r) := (hl.frame.observe hj (by norm_num) hr.quiet).1
  rw [(hh.fields v b).2,addFields,central,mul_sum]
  exact sum_congr rfl fun i _ => by rw [hw hr,mul_left_comm]

theorem GaussianDomain.signal (d : GaussianDomain A N Λ) (hl : Patch A univ l₀)
    (ha : Coeff A) (hΛ : 0 < Λ) (hf : Tame φ) (hj : ∃ g H, Jet φ g H (1/12500))
    (hh : Tame h₀) (ht : Tame t₀)
    (hs : SignalBound (cap l₀) (· ∈ zone A X) r₀
      (pool l₀ (addFields v b (shell φ)))
      (pool l₀ (addFields v b (observed φ h₀)))
      (pool l₀ (addFields v b (observed φ t₀)))) :
    SignalBound (whole A N) (· ∈ zone A X) r₀
      (central A Λ v b (shell φ))
      (central A Λ v b (observed φ h₀))
      (central A Λ v b (observed φ t₀)) := by
  obtain ⟨K,hK,h₁,h₂⟩ := d.signed_fields hl ha hΛ hf hj v b
  rw [cap_whole hl] at hs
  refine ⟨fun x hx => ?_,?_,fun x hx => ?_⟩
  · have hv := hs.decay x hx
    rw [h₁,h₁,mul_left_comm] at hv
    exact le_of_mul_le_mul_left hv hK
  · have hv := hs.start
    rw [h₁,h₂ _ hh,h₂ _ ht,div_eq_mul_inv,mul_assoc,← mul_sub,mul_left_comm] at hv
    rw [div_eq_mul_inv]
    exact le_of_mul_le_mul_left hv hK
  have hv := hs.shift x hx
  rw [h₂ _ ht,h₁,abs_mul,abs_of_pos hK,mul_left_comm _ K] at hv
  exact le_of_mul_le_mul_left hv hK

end Exciton.Boreas.Vortex
