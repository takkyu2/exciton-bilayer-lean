module

public import Exciton.GlazePaired

/-! Secants of a primitive inherit the response graph by a scalar mean value argument. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

variable [FiniteDimensional ℝ E] {v₀ : E} {ℓ T : E →ₗ[ℝ] ℝ}
    {P H : ℝ → E →ₗ[ℝ] E} {r s t : ℝ}

def chord (P : ℝ → E →ₗ[ℝ] E) (s t : ℝ) : E →ₗ[ℝ] E :=
  (t-s)⁻¹ • (P t-P s)

omit [FiniteDimensional ℝ E] in
theorem chord_apply (P : ℝ → E →ₗ[ℝ] E) (s t : ℝ) (y : E) :
    chord P s t y = (t-s)⁻¹ • (P t y - P s y) := by
  simp only [chord,LinearMap.smul_apply,LinearMap.sub_apply]

theorem linear_deriv {f : ℝ → E} (h : HasDerivAt f x s) (T : E →ₗ[ℝ] ℝ) :
    HasDerivAt (fun t => T (f t)) (T x) s :=
  (LinearMap.toContinuousLinearMap T).hasFDerivAt.comp_hasDerivAt s h

theorem chord_select (hp : ∀ x y, HasDerivAt (fun t => P t y) (H x y) x)
    (hst : s < t) (y : E) (T : E →ₗ[ℝ] ℝ) :
    ∃ r ∈ Set.Ioo s t, T (H r y) = T (chord P s t y) := by
  have hd (x : ℝ) := linear_deriv (hp x y) T
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope (fun x => T (P x y))
    (fun x => T (H x y)) hst (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => hd x)
  refine ⟨r,hr,?_⟩
  rw [he,chord_apply,map_smul,map_sub,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem chord_graph (hp : ∀ x y, HasDerivAt (fun t => P t y) (H x y) x)
    (hb : Fits W B d) (hg : ∀ r, Graph W B (H r) z d c) (hst : s < t) :
    Graph W B (chord P s t) z d c := by
  refine margin_nonneg.mpr fun y => ?_
  let q := chord P s t y
  let T := tangent W B d (y-z) q
  obtain ⟨r,_,he⟩ := chord_select hp hst y T
  have hm := (margin_nonneg.mp (hg r) y).trans (hb.support (y-z) q (H r y))
  change 0 ≤ margin W B d c (y-z) q + T (H r y-q) at hm
  rw [map_sub,he,show chord P s t y = q from rfl,sub_self,add_zero] at hm
  exact hm

theorem score_mono (hp : ∀ x y, HasDerivAt (fun t => P t y) (H x y) x)
    (ha : ∀ r, 0 < 1+ℓ (H r v₀)) :
    StrictMono (fun x => x + ℓ (P x v₀)) := by
  refine strictMono_of_deriv_pos fun r => ?_
  have hh : HasDerivAt (fun x => x + ℓ (P x v₀)) (1+ℓ (H r v₀)) r :=
    (hasDerivAt_id' r).add (linear_deriv (hp r v₀) ℓ)
  rw [hh.deriv]
  exact ha r

end Exciton.Glaze
