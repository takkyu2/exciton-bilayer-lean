module

public import Exciton.VortPin

/-! Every full sweep has one positive normalization in pinned coordinates. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Glaze MeasureTheory Filter Topology
variable {A : ι → ℝ} {Λ α : ℝ} {φ : Wind N → ℝ} {p w : Wind N} {l₀ : List (Wind N)}


omit [∀ i, NeZero (N i)] in
theorem grad_in_pinned (A : ι → ℝ) (hΛ : 0 < Λ) (u : Point N → ℝ) :
    grad A u ∈ LinearMap.range (pinnedMap N A Λ) := by
  refine ⟨Λ⁻¹ • restrict0 u,?_⟩
  rw [pinnedMap_grad,extend_smul,smul_inv_smul₀ hΛ.ne']
  apply wind_ext
  rintro (i|i|i) x <;> simp [grad,fd,extend_restrict]

theorem pinned_range (h : Patch A univ l₀) (hΛ : 0 < Λ) :
    LinearMap.range (chart l₀) = LinearMap.range (pinnedMap N A Λ) := by
  ext p
  rw [chart_range h.frame]
  constructor
  · intro he
    have hg := h.cov_in (M:=LinearMap.range (pinnedMap N A Λ))
      (fun i _ => grad_in_pinned A hΛ (fun x => if x=i then 1 else 0)) p
    rwa [he] at hg
  rintro ⟨t,rfl⟩
  have hh := whole_grad A (Λ • extend t)
  rw [← cap_whole h,cap_apply,sub_eq_zero] at hh
  rw [pinnedMap_grad]
  exact hh.symm

def anchored (A : ι → ℝ) (Λ : ℝ) (f : Wind N → ℝ) (p : Wind N) :=
  ∫ t, f (p+pinnedMap N A Λ t)

theorem common_integral (h : Patch A univ l₀) (ha : Coeff A) (hΛ : 0 < Λ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (f : Wind N → ℝ), Admits l₀ f → Measurable f → (∀ x, 0 ≤ f x) →
      ∀ p, pool l₀ f p = c * anchored A Λ f p := by
  obtain ⟨c,hc,he⟩ := linear_change _ _ (chart_inj h.frame) (pinned_inj ha hΛ) (pinned_range h hΛ)
  exact ⟨c,hc,fun f hf hm hn p => (pool_product hf hm hn p).2.symm.trans
    (he (fun x => f (p+x)))⟩

end Exciton.Boreas.Vortex
