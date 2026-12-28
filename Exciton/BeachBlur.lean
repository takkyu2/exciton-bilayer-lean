module

public import Exciton.BeachColumn

/-! Preserve the column bound while approximating uniformly with smooth functions. -/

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

theorem ReadBound.blur (h : ReadBound p f) (b : ContDiffBump (0 : Wind N)) :
    ReadBound p (Vortex.blur b f) := by
  intro u hu x y
  have hc := h.uniform.continuous
  let D := (1/100000*‖weight u p‖) * ‖weight u⁻¹ (x-y)‖
  rw [Vortex.blur,Vortex.blur,← integral_sub (blur_int b hc x) (blur_int b hc y),← Real.norm_eq_abs]
  calc
    _ ≤ _ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, b.normed MeasureTheory.volume z * D := by
      apply integral_mono ((blur_int b hc x).sub (blur_int b hc y)).norm
        (b.integrable_normed.mul_const D)
      intro z
      have hn := b.nonneg_normed (μ:=MeasureTheory.volume) z
      simp only [Pi.sub_apply,← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg hn]
      apply mul_le_mul_of_nonneg_left _ hn
      simpa only [sub_sub_sub_cancel_right] using h u hu (x-z) (y-z)
    _ = _ := by rw [integral_mul_const,b.integral_normed,one_mul]

theorem ReadBound.approx (h : ReadBound p f) (ht : Tame f) (hε : 0 < ε) :
    ∃ g, Tame g ∧ LocalReading p g ∧ ∀ x, |g x-f x| ≤ ε := by
  obtain ⟨b,hb⟩ := blur_close h.uniform hε
  exact ⟨_,ht.blur b,(h.blur b).local (blur_smooth b ht.1) (ht.blur b),hb⟩

theorem ReadBound.above (h : ReadBound p f) (ht : Tame f) (hε : 0 < ε) :
    ∃ g, Tame g ∧ LocalReading p g ∧ ∀ x, f x ≤ g x ∧ |g x-f x| ≤ 2*ε := by
  obtain ⟨b,hb⟩ := blur_close h.uniform hε
  let g := fun x => Vortex.blur b f x+ε
  have hc : ContDiff ℝ 2 g := (blur_smooth b ht.1).add contDiff_const
  have hh : ReadBound p g := fun u hu x y => by
    simpa only [g,add_sub_add_right_eq_sub] using (h.blur b) u hu x y
  obtain ⟨_,K,hK⟩ := ht.blur b
  have hg : Tame g := ⟨hc.continuous,K+|ε|,fun x => (abs_add_le ..).trans (add_le_add (hK _) le_rfl)⟩
  refine ⟨_,hg,hh.local hc hg,fun x => ?_⟩
  unfold g
  constructor
  · linarith only [(abs_le.mp (hb x)).1]
  rw [abs_le]; constructor <;> linarith only [abs_le.mp (hb x),hε]

end Exciton.Boreas.Vortex
