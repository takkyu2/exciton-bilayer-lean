module

public import Exciton.VortCorner

/-! A weighted rectangle criterion for the Hessian used at the first scale. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

open Real Glaze Filter Topology
variable {φ ψ : Wind N → ℝ} {α β γ : ℝ} {w : Point N → ℝ}

def testing (w : Point N → ℝ) := (∀ x, 0 < w x) ∧ ∀ x, Boreas.Slow 0 x w

def chargeNorm (w : Point N → ℝ) (a b : Wind N) :=
  (‖weight w a‖^2 + ‖weight w⁻¹ b‖^2)/2

def Rectangles (φ : Wind N → ℝ) (α : ℝ) :=
  ∀ w, testing w → ∀ x a b : Wind N, ∀ s t : ℝ,
    |corner φ x (s • a) (t • b)| ≤ |t| * (|s| * (α * chargeNorm w a b))

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem testing_one (N : ι → ℕ) : testing (N:=N) 1 := by
  refine ⟨fun _ => zero_lt_one,fun x y => ?_⟩
  have hp : 1 ≤ exp (20 + rangeD 0 x y/8) := Real.one_le_exp_iff.mpr
    (by linarith only [range_nn 0 x y])
  simp [hp]

omit [DecidableEq ι] [Fintype ι] [∀ i, NeZero (N i)] in
theorem weight_one (a : Wind N) : weight 1 a = a := by
  apply wind_ext
  simp

theorem Rectangles.add (h : Rectangles φ α) (g : Rectangles ψ β) :
    Rectangles (fun p => φ p + ψ p) (α+β) := by
  intro w hw x a b s t
  have hs := (abs_add_le _ _).trans (add_le_add (h w hw x a b s t) (g w hw x a b s t))
  rw [add_mul,mul_add,mul_add]
  convert hs using 2
  unfold corner; ring

theorem Rectangles.mono (h : Rectangles φ α) (he : α ≤ β) : Rectangles φ β := by
  intro w hw x a b s t
  refine (h w hw x a b s t).trans ?_
  unfold chargeNorm
  gcongr

theorem Rectangles.weighted (h : Rectangles φ α) (hf : ContDiff ℝ 2 φ)
    (ha : 0 < α) (hw : testing w) (x a : Wind N) :
    ‖weight w (curvature φ x a)‖ ≤ α * ‖weight w a‖ := by
  let z := weight w (curvature φ x a)
  have hi : ∀ y, w⁻¹ y * w y = 1 := fun y => inv_mul_cancel₀ (hw.1 y).ne'
  have hh := (le_abs_self _).trans (corner_curvature hf x (α • a) (weight w z)
    (h w hw _ _ _))
  rw [map_smul,map_smul,smul_eq_mul,← weight_sym,show weight w (curvature φ x a) = z from rfl,
    dot_self,chargeNorm,weight_inv hi,map_smul,norm_smul,Real.norm_of_nonneg ha.le,mul_pow] at hh
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  have ht := le_of_mul_le_mul_left hh ha
  change ‖z‖^2 ≤ _
  linarith only [ht]

theorem Rectangles.mild (h : Rectangles φ α) (hf : ContDiff ℝ 2 φ) (ha : 0 < α) :
    MildField φ α := by
  refine ⟨_,_,smooth_jet hf ha.le ?_,fun w hw hs => h.weighted hf ha ⟨hw,hs⟩⟩
  intro x a
  simpa only [weight_one] using h.weighted hf ha (testing_one N) x a

end Exciton.Boreas.Vortex
