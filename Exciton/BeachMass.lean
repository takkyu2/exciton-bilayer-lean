module

public import Exciton.BeachFit

/-! Keep a definite portion of the central mass when the potential is mollified. -/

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

omit [DecidableEq ι] in
theorem grain_charge (N : ι → ℕ) : exp (grainSize N) ≤ 101/100 := by
  have hg := grain_le N
  have hh := grain_pos N
  have hf := Real.abs_exp_sub_one_le (show |grainSize N| ≤ 1 by
    rw [abs_of_pos hh]; linarith only [hg])
  rw [abs_of_pos hh] at hf
  linarith only [(abs_le.mp hf).2,hg]

theorem grain_upper (he : ∀ p, |ψ p-φ p| ≤ grainSize N) (p) :
    shell φ p ≤ 101/100 * shell ψ p :=
  (perturb_le (fun x => (abs_le.mp (he x)).2) p).trans
    (mul_le_mul_of_nonneg_right (grain_charge N) (shell_pos ..).le)

theorem GaussianDomain.keep_mass (d : GaussianDomain A N Λ) [Nonempty I]
    (hφ : Tame φ) (hψ : Tame ψ) (hf : Tame f) (hg : Tame g) (h₀ : ∀ p, 0 ≤ f p)
    (h₁ : ∀ p, f p ≤ g p) (he : ∀ p, |ψ p-φ p| ≤ grainSize N)
    (hm : 9/10*central A Λ Q k₀ (shell φ) 0 ≤ central A Λ Q k₀ (observed φ f) 0) :
    3/4*central A Λ Q k₀ (shell ψ) 0 ≤ central A Λ Q k₀ (observed ψ g) 0 := by
  have hh : ∀ p, |φ p-ψ p| ≤ grainSize N := fun p => (abs_sub_comm ..).trans_le (he p)
  have h₂ := d.central_le (v:=Q) (b:=k₀) hψ.envelope hφ.envelope (grain_upper hh) 0
  have h₃ := d.central_le (v:=Q) (b:=k₀) (hφ.mark hf) (hψ.mark hg) (α:=101/100)
    (fun p => by
      rw [observed,observed,← mul_assoc]
      exact mul_le_mul (grain_upper he p) (h₁ p) (h₀ p)
        (mul_nonneg (by norm_num) (shell_pos ..).le)) 0
  linarith only [h₂,h₃,hm,d.central_pos (v:=Q) (b:=k₀) hφ 0]

end Exciton.Boreas.Vortex
