module

public import Exciton.FloeDomain

/-! Absolute integrability of bounded continuous perturbations, including signed observables. -/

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

def Dominated (f : Wind N → ℝ) :=
  Continuous f ∧ ∃ M : ℝ, ∀ x, |f x| ≤ M * shell (0 : Wind N → ℝ) x

def Tame (φ : Wind N → ℝ) :=
  Continuous φ ∧ ∃ M : ℝ, ∀ x, |φ x| ≤ M

theorem Tame.envelope (h : Tame φ) : Dominated (shell φ) := by
  obtain ⟨hf,M,hM⟩ := h
  refine ⟨by unfold shell; fun_prop,M.exp,fun x => ?_⟩
  rw [abs_of_pos (shell_pos ..),shell,shell,← exp_add,exp_le_exp,Pi.zero_apply]
  linarith only [(abs_le.mp (hM x)).1]

theorem Tame.blur (h : Tame φ) (b : ContDiffBump (0 : Wind N)) :
    Tame (Vortex.blur b φ) := by
  obtain ⟨hf,M,hM⟩ := h
  refine ⟨(blur_smooth _ hf).continuous,M,fun p => ?_⟩
  rw [Vortex.blur,← Real.norm_eq_abs]
  calc
    _ ≤ _ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, b.normed MeasureTheory.volume z * M := by
      apply integral_mono (blur_int b hf p).norm (b.integrable_normed.mul_const M)
      intro z
      have hn := b.nonneg_normed (μ:=MeasureTheory.volume) z
      simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg hn]
      exact mul_le_mul_of_nonneg_left (hM _) hn
    _ = _ := by rw [integral_mul_const,b.integral_normed,one_mul]

variable (h : GaussianDomain A N Λ)

include h in
theorem GaussianDomain.base (p : Wind N) :
    Integrable (fun t => shell (0 : Wind N → ℝ) (p+pinnedMap N A Λ t)) := by
  by_contra hn
  exact (h.pos p).ne' (integral_undef hn)

include h in
theorem GaussianDomain.integrable (hf : Dominated f) (p : Wind N) :
    Integrable (fun t => f (p+pinnedMap N A Λ t)) := by
  obtain ⟨hc,M,hM⟩ := hf
  refine ((h.base p).const_mul M).mono'
    (hc.comp (continuous_const.add (pinnedMap N A Λ).continuous_of_finiteDimensional)).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]
  exact hM _

include h in
theorem GaussianDomain.summable (hf : Dominated f) (p : Wind N) :
    Summable (fun k => anchored A Λ f (p+winding A N Λ k)) := by
  obtain ⟨M,hM⟩ := hf.2
  refine ((h.converges p).mul_left M).of_norm_bounded (fun k => ?_)
  let q := p + winding A N Λ k
  change ‖∫ t, f (q+pinnedMap N A Λ t)‖ ≤ M * ∫ t, shell (0 : Wind N → ℝ) (q+pinnedMap N A Λ t)
  rw [← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (h.integrable hf q).norm ((h.base q).const_mul M) (fun t => ?_))
  simp only [Real.norm_eq_abs]
  exact hM _

include h in
theorem GaussianDomain.wound (hf : Dominated f) (w p : Wind N) :
    Summable (fun k => anchored A Λ f (w+winding A N Λ k+p)) := by
  simpa only [add_right_comm w p] using h.summable hf (w+p)

include h in
theorem GaussianDomain.anchor_le (hf : Dominated f) (hg : Dominated g)
    (he : ∀ x, f x ≤ α * g x) (p : Wind N) :
    anchored A Λ f p ≤ α * anchored A Λ g p := by
  rw [anchored,anchored,← integral_const_mul]
  exact integral_mono (h.integrable hf p) ((h.integrable hg p).const_mul α) fun _ => he _

end Exciton.Boreas.Vortex
