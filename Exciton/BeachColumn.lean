module

public import Exciton.BeachSmooth

/-! Recover smooth test columns from two point weighted Lipschitz estimates. -/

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

def ReadBound (p : Wind N) (f : Wind N → ℝ) :=
  ∀ u, testing u → ∀ x y, |f x - f y| ≤
    (1/100000*‖weight u p‖) * ‖weight u⁻¹ (x-y)‖

theorem ReadBound.uniform (h : ReadBound p f) : UniformContinuous f := by
  apply LipschitzWith.uniformContinuous (K:=⟨1/100000*‖p‖,by positivity⟩)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq,dist_eq_norm]
  change _ ≤ 1/100000*‖p‖ * ‖x-y‖
  simpa only [weight_one,inv_one] using h 1 (testing_one _) x y

theorem ReadBound.column (h : ReadBound p f) (hf : ContDiff ℝ 2 f)
    (u : Point N → ℝ) (hu : testing u) (x) :
    ‖weight u (raised f x)‖ ≤ 1/100000*‖weight u p‖ := by
  let z := weight u (raised f x)
  have hi : ∀ y, u⁻¹ y * u y = 1 := fun y => inv_mul_cancel₀ (hu.1 y).ne'
  have hd := smooth_value hf x (weight u z) 0
  simp only [zero_smul,add_zero] at hd
  have he : |dot (weight u z) (raised f x)| ≤ (1/100000*‖weight u p‖)*‖z‖ := by
    apply slope_major hd
    intro t
    have ht := h u hu (x+t • weight u z) x
    rw [add_sub_cancel_left,map_smul,weight_inv hi,norm_smul,Real.norm_eq_abs,mul_left_comm] at ht
    simpa only [zero_smul,add_zero] using ht
  rw [← weight_sym,show weight u (raised f x) = z from rfl,dot_self,abs_of_nonneg (sq_nonneg _),
    sq] at he
  change ‖z‖ ≤ _
  rcases (norm_nonneg z).eq_or_lt with hz|hz
  · rw [← hz]; positivity
  exact le_of_mul_le_mul_right he hz

theorem ReadBound.local (h : ReadBound p f) (hf : ContDiff ℝ 2 f) (ht : Tame f) :
    LocalReading p f := by
  refine ⟨raised f,⟨ht.quiet,?_,smooth_value hf⟩,fun u hu hs => h.column hf _ ⟨hu,hs⟩⟩
  refine ⟨fun x y => continuous_iff_continuousAt.mpr fun s =>
    (smooth_slope hf x y s).continuousAt,1/100000*‖p‖,by positivity,fun x => ?_⟩
  simpa only [weight_one] using h.column hf _ (testing_one N) x

end Exciton.Boreas.Vortex
