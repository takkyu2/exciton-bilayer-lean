module

public import Exciton.PearlTone
public import Exciton.HailOrder

/-! Reality of the central charged expectation under inversion on the swept subspace. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {r h : E → ℝ} {b : E → E} {l m : List E}

variable {φ : (E → ℝ) → ℝ} {U V T : E → ℂ} {q q' : ℂ}
open scoped ComplexConjugate

variable {P : E → ℂ} {α β γ ε τ η κ δ : ℝ}

variable {m₀ n₀ j₀ : ℕ} {l₀ : List E}

variable {L₀ : E →ₗ[ℝ] ℝ} {S₀ : Submodule ℝ E}
open Boreas.Vortex

theorem pool_reverse (l : List E) (r : E → ℝ) (x : E) :
    pool l (fun y => r (-y)) x = pool l r (-x) := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    rw [pool,pool,← ih (fun y => ∫ t : ℝ, r (y+t • a))]
    congr 1
    funext y
    simp only [neg_add,← neg_smul]
    exact integral_neg_eq_self (fun t : ℝ => r (-y+t • a)) volume

theorem pool_odd (hl : ∀ a ∈ l, a ∈ S₀) (hr : ∀ y ∈ S₀, r (-y) = -r y) :
    pool l r 0 = 0 := by
  have hh := pool_eq_on (f:=fun y => r (-y)) (f':=fun y => (-1)*r y) hl
    (fun y hy => by rw [hr y hy,neg_one_mul]) S₀.zero_mem
  rw [pool_reverse,neg_zero,pool_mul] at hh
  linarith only [hh]

variable [FiniteDimensional ℝ E]

theorem Tray.imag_zero (e : Tray l f g H D) (hl : ∀ a ∈ l, a ∈ S₀)
    (hf : ∀ y ∈ S₀, shell f (-y) = shell f y) (L₀ : E →ₗ[ℝ] ℝ) :
    (glint l f (phasor L₀) 0).im = 0 := by
  have h := (e.frame.observe e.jet e.small (phasor_pure L₀).tone.quiet.imag).2 0
  have he : pool l (fun y => shell f y * (phasor L₀ y).im) 0 = 0 := by
    apply pool_odd hl
    intro y hy
    simp only [hf y hy,phasor_im,map_neg,Real.sin_neg,mul_neg]
  rw [he,map_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (Real.exp_pos _).ne'

end Exciton.Glaze
