module

public import Exciton.BeachRough

/-! Compensate the change of background density in the charged test exactly. -/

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

def reweight (φ ψ : Wind N → ℝ) (V₀ : Wind N → ℂ) (p : Wind N) :=
  (exp (ψ p-φ p):ℂ)*V₀ p

theorem reweight_eq (A : ι → ℝ) (Λ : ℝ) (x y : Point N) (φ ψ : Wind N → ℝ)
    (V₀ : Wind N → ℂ) :
    observed ψ (phaseRead A Λ x y (reweight φ ψ V₀)) =
      observed φ (phaseRead A Λ x y V₀) := by
  funext p
  rw [observed,observed,phaseRead,charged,phaseRead,charged,reweight,mul_left_comm,
    Complex.re_ofReal_mul,← mul_assoc,shell,shell,← exp_add]
  congr 2
  ring

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem grain_perturb (he : ∀ p, |ψ p-φ p| ≤ grainSize N) (p) :
    |exp (ψ p-φ p)-1| ≤ 2*grainSize N := by
  have hh := he p
  exact (Real.abs_exp_sub_one_le (hh.trans ((grain_le _).trans (by norm_num)))).trans
    (by linarith only [hh])

theorem RoughReadings.modify (h : RoughReadings z₁ z₂ f U₀ V₀) (hφ : Tame φ) (hψ : Tame ψ)
    (he : ∀ p, |ψ p-φ p| ≤ grainSize N) :
    Continuous (reweight φ ψ V₀) ∧ Quiet (reweight φ ψ V₀) ∧
      ∀ p, ‖reweight φ ψ V₀ p - V₀ p‖ ≤ 8*grainSize N := by
  have hc : Continuous (reweight φ ψ V₀) :=
    (Complex.continuous_ofReal.comp (hψ.1.sub hφ.1).rexp).mul h.joint
  have hs (p) : ‖reweight φ ψ V₀ p - V₀ p‖ ≤ 8*grainSize N := by
    rw [reweight,← sub_one_mul,← Complex.ofReal_one,← Complex.ofReal_sub,norm_mul,
      Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul (grain_perturb he p) (h.bound p).2 (norm_nonneg _)
      (by have := grain_pos N; positivity)).trans_eq (by ring)
  refine ⟨hc,⟨fun x y => hc.comp (by fun_prop),5,by norm_num,fun p => ?_⟩,hs⟩
  linarith only [norm_sub_norm_le (reweight φ ψ V₀ p) (V₀ p),hs p,(h.bound p).2,grain_le N]

end Exciton.Boreas.Vortex
