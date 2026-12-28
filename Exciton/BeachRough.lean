module

public import Exciton.BeachBlur

/-! Small variations of a signed integrand can be absorbed into a complex reading. -/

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

theorem signal_le (m : ℕ) : signalError m ≤ 1/1000000 := by
  have he : Boreas.gain 0 m ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [gain_sq,pow_zero,one_pow]
    exact div_le_self zero_le_one (one_le_pow₀ (by norm_num))
  unfold signalError
  linarith only [he]

def grainSize (N : ι → ℕ) := signalError (extent N)/100

omit [DecidableEq ι] in
theorem grain_pos (N : ι → ℕ) : 0 < grainSize N :=
  div_pos (signalError_pos _) (by norm_num)

omit [DecidableEq ι] in
theorem grain_le (N : ι → ℕ) : grainSize N ≤ 1/100000000 := by
  unfold grainSize; linarith only [signal_le (extent N)]

structure RoughReadings (z₁ z₂ : Wind N) (f : Wind N → ℝ) (U₀ V₀ : Wind N → ℂ) : Prop where
  size : ∀ p, f p ∈ Set.Icc (0:ℝ) (3/2)
  real : ReadBound z₁ f
  left : ReadBound z₂ (fun p => (U₀ p).re)
  right : ReadBound z₂ (fun p => (U₀ p).im)
  small : ∀ p, ‖U₀ p - 1‖ ≤ 1/2000
  joint : Continuous V₀
  close : ∀ p, ‖V₀ p - U₀ p*(f p:ℂ)‖ ≤ signalError (extent N)/2

theorem RoughReadings.bound (h : RoughReadings z₁ z₂ f U₀ V₀) (p) :
    ‖U₀ p‖ ≤ 2 ∧ ‖V₀ p‖ ≤ 4 := by
  have h₁ := norm_sub_norm_le (U₀ p) 1
  rw [norm_one] at h₁
  have h₂ : ‖U₀ p‖ ≤ 2 := by linarith only [h₁,h.small p]
  have he := norm_sub_norm_le (V₀ p) (U₀ p*(f p:ℂ))
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.size p).1] at he
  refine ⟨h₂,?_⟩
  linarith only [he,h.close p,signal_le (extent N),
    mul_le_mul h₂ (h.size p).2 (h.size p).1 (by norm_num : (0:ℝ) ≤ 2)]

theorem RoughReadings.tame (h : RoughReadings z₁ z₂ f U₀ V₀) : Tame f :=
  ⟨h.real.uniform.continuous,3/2,fun p => (abs_of_nonneg (h.size p).1).trans_le (h.size p).2⟩

end Exciton.Boreas.Vortex
