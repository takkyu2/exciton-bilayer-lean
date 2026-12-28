module

public import Exciton.PearlSignal
public import Exciton.FloeBend

/-! Transport signed bounded observations to the pinned coordinates. -/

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

variable {r₀ h₀ t₀ : Wind N → ℝ} {Q : Wind N →ₗ[ℝ] ℝ} {U₀ V₀ : Wind N → ℂ}
    {M K : ℝ} {I : Type} [Fintype I] {v : I → Wind N} {b : I → ℝ}

theorem Tame.quiet (ht : Tame r₀) : Quiet r₀ := by
  obtain ⟨hc,K,hk⟩ := ht
  exact ⟨fun x y => hc.comp (by fun_prop),K,(abs_nonneg _).trans (hk 0),
    fun x => by rw [Real.norm_eq_abs]; exact hk x⟩

theorem Tame.mark (hf : Tame φ) (hr : Tame r₀) : Dominated (observed φ r₀) := by
  obtain ⟨hc,K,hk⟩ := hr
  obtain ⟨he,M,hm⟩ := hf.envelope
  refine ⟨he.mul hc,K*M,fun x => ?_⟩
  rw [observed,abs_mul,mul_comm _ |r₀ x|,mul_assoc]
  exact mul_le_mul (hk x) (hm x) (abs_nonneg _) ((abs_nonneg _).trans (hk x))

theorem charged_tame (Q : Wind N →ₗ[ℝ] ℝ) (hv : Quiet V₀) (hc : Continuous V₀) :
    Tame (charged Q V₀) := by
  obtain ⟨K,_,hk⟩ := hv.limit
  have he : Continuous (phasor Q) := by
    have := Q.continuous_of_finiteDimensional
    unfold phasor volts
    fun_prop
  refine ⟨Complex.continuous_re.comp (he.mul hc),K,fun z => (Complex.abs_re_le_norm _).trans ?_⟩
  rw [norm_mul,phasor_norm,one_mul]
  exact hk z

theorem GaussianDomain.signed_anchor (d : GaussianDomain A N Λ) (hl : Patch A univ l₀)
    (hf : Tame φ) (hj : ∃ g H, Jet φ g H (1/12500))
    (hm : ∀ g : Wind N → ℝ, Admits l₀ g → Measurable g → (∀ x, 0 ≤ g x) →
      ∀ p, pool l₀ g p = K * anchored A Λ g p) (hr : Tame r₀) (p : Wind N) :
    pool l₀ (observed φ r₀) p = K * anchored A Λ (observed φ r₀) p := by
  obtain ⟨g,H,hj⟩ := hj
  obtain ⟨M,h₁⟩ := hr.2
  have hc := hr.quiet.plus (Quiet.fixed M)
  have h₀ := hl.frame.resolve hj (by norm_num)
  have he := (hl.frame.observe hj (by norm_num) hr.quiet).2 p
  have h₂ := hl.frame.observe hj (by norm_num) hc
  have ht := hf.mark (r₀:=fun x => r₀ x+M) ⟨hr.1.add continuous_const, M+|M|,fun x =>
    (abs_add_le ..).trans (add_le_add (h₁ _) le_rfl)⟩
  have hu := hm _ h₂.1 ht.1.measurable
    (fun x => mul_nonneg (shell_pos ..).le (by linarith only [(abs_le.mp (h₁ x)).1])) p
  have hs := hm _ h₀.1 hf.envelope.1.measurable (fun _ => (shell_pos ..).le) p
  rw [h₂.2] at hu
  have hx := ((hl.frame.ready hj (by norm_num)).survey
    (hj.enlarge (by norm_num))).1 (cap l₀ p)
  change shell _ _ * survey _ _ _ _ = _ at hu
  rw [hx.plus hr.quiet (Quiet.fixed M),hx.fixed,anchored] at hu
  simp only [mul_add] at hu
  have hi := d.integrable (hf.mark hr) p
  unfold observed at hi
  rw [integral_add hi ((d.integrable hf.envelope p).mul_const M),
    integral_mul_const] at hu
  rw [h₀.2.1] at hs
  unfold survey at hu
  unfold anchored at hs ⊢
  unfold observed
  linarith only [hu,he,congrArg (· * M) hs]

end Exciton.Boreas.Vortex
