module

public import Exciton.OpalGlobal

/-! Multiply a pure complex phase by a local observation close to one. -/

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

structure PureTone (P U : E → ℂ) : Prop where
  tone : Toned U
  unit : ∀ x, ‖U x‖ = 1
  exact_deriv : ∀ y x, pulse U y x = P y*U x

structure SmallFactor (W : E →ₗ[ℝ] E) (T : E → ℂ) (α η K : ℝ) : Prop where
  tone : Toned T
  nn : 0 ≤ η
  bound : ∀ x, ‖T x-1‖ ≤ K
  low : K ≤ 1/2
  deriv : ∀ y x, ‖pulse T y x‖ ≤ η/2*α*‖W y‖

theorem SmallFactor.large (h : SmallFactor W T α η K) (x : E) : 1/2 ≤ ‖T x‖ := by
  have ht := norm_sub_norm_le (1:ℂ) (T x)
  rw [norm_sub_rev,norm_one] at ht
  linarith only [ht,h.bound x,h.low]

theorem SmallFactor.upper (h : SmallFactor W T α η K) (x : E) : ‖T x‖ ≤ 2 := by
  have ht := norm_sub_norm_le (T x) (1:ℂ)
  rw [norm_one] at ht
  linarith only [ht,h.bound x,h.low]

theorem PureTone.beam (hu : PureTone P U) (W : E →ₗ[ℝ] E) (ha : 0 ≤ α) (ht : 0 ≤ τ) :
    Beam W P U α τ := by
  refine ⟨hu.tone,fun y x => ?_⟩
  rw [rest,hu.exact_deriv,sub_self,norm_zero]
  positivity

theorem PureTone.product (hu : PureTone P U) (hh : SmallFactor W T α η K)
    (ha : 0 ≤ α) (hτ : η ≤ τ) : Beam W P (fun z => U z*T z) α τ := by
  have hn := hh.nn
  refine ⟨hu.tone.prod hh.tone,fun y x => ?_⟩
  rw [rest,hu.tone.pulse_prod hh.tone,hu.exact_deriv,mul_assoc (P _),add_sub_cancel_left,
    norm_mul,norm_mul,hu.unit,one_mul,one_mul]
  apply (hh.deriv y x).trans
  have ht : η/2 ≤ τ*‖T x‖ := (div_le_div_of_nonneg_right hτ (by norm_num : (0:ℝ) ≤ 2)).trans
    (by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (hh.large x) (hn.trans hτ))
  linarith only [mul_le_mul_of_nonneg_right ht (mul_nonneg ha (norm_nonneg (W y)))]

end Exciton.Glaze
