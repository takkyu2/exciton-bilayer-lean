module

public import Exciton.HarborTrial

/-! Cancel the common Gaussian shell in both the lower mass and the charged identity. -/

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

theorem fixed_shell (Q₁ : ι → Arc) (G : ℂ → (Point N → ℝ) → ℝ) (ξ : ℝ) (p : Wind N) :
    shell (fixedFee Q₁ G ξ) p = shell (feeOnWind Q₁) p * exp (spread G ξ (radianMap N Q₁ p)) := by
  rw [shell,shell,fixedFee,← exp_add]
  congr 1; ring

theorem low_shell (Q₁ : ι → Arc) (b : Knots.Basin (spread G) K₀ (sizeR N) d₀) (p : Wind N) :
    shell (lowFee b Q₁) p = shell (feeOnWind Q₁) p * exp (b.low (radianMap N Q₁ p)) := by
  rw [shell,shell,lowFee,← exp_add]
  congr 1; ring

namespace Trial
variable (h : Trial x y G b.low χ ξ g₀ U₁ V₁)
include h

theorem enough (hp : Wound (radianMap N Q₁ p) u) :
    99/100 * shell (lowFee b Q₁) p ≤
      observed (fixedFee Q₁ G ξ) (g₀ ∘ radianMap N Q₁) p := by
  rw [observed,Function.comp_apply,fixed_shell,low_shell,mul_left_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.mass _ _ hp) (shell_pos ..).le

theorem transfer (hp : Wound (radianMap N Q₁ p) u) :
    (shell (fixedFee Q₁ G ξ) p:ℂ) * V₁ (radianMap N Q₁ p) =
      (shell (lowFee b Q₁) p:ℂ) * χ u := by
  rw [fixed_shell,low_shell,Complex.ofReal_mul,Complex.ofReal_mul,mul_assoc,mul_assoc,
    h.value _ _ hp]

end Trial

theorem Transmission.carry (h : Transmission x y G b.low χ)
    (hf : Continuous (shell (fixedFee Q₁ G 0))) (hl : Continuous (shell (lowFee b Q₁))) :
    ∃ Z, Carried Q₁ χ Z := by
  obtain ⟨g,U,V,ht⟩ := h.trial 0 (by norm_num)
  let v := fun p => (shell (fixedFee Q₁ G 0) p:ℂ)*V (radianMap N Q₁ p)/(shell (lowFee b Q₁) p:ℂ)
  have hn (p : Wind N) : (shell (lowFee b Q₁) p:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (shell_pos ..).ne'
  have hc : Continuous v := ((Complex.continuous_ofReal.comp hf).mul
      (ht.bounds.joint.comp (radianMap N Q₁).continuous_of_finiteDimensional)).div
      (Complex.continuous_ofReal.comp hl) hn
  refine ⟨fun p => Glide.constrain 4 0 (v p),
    Glide.constrain_cont (by norm_num) continuous_const hc,fun p => ?_,fun p t hp => ?_⟩
  · simpa only [sub_zero] using Glide.constrain_bound (by norm_num : (0:ℝ) < 4) 0 (v p)
  have he : v p = χ t := by
    unfold v
    rw [ht.transfer hp,mul_div_cancel_left₀ _ (hn p)]
  rw [he,Glide.constrain_exact (by norm_num) (by rw [sub_zero]; exact h.bound _)]

end Exciton.Boreas.Vortex
