module

public import Exciton.VortChart

/-! A common positive multiplier for all integrals in linear coordinates. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open MeasureTheory Filter

variable {I K : Type} [Fintype I] [Fintype K]

theorem haar_change (e : (I → ℝ) ≃ₗ[ℝ] (K → ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : (K → ℝ) → ℝ,
      (∫ t, f (e t)) = c * ∫ t, f t := by
  let u := e.toContinuousLinearEquiv
  let v := u.toHomeomorph.toMeasurableEquiv
  let μ : Measure (K → ℝ) := Measure.map v MeasureTheory.volume
  let ν : Measure (K → ℝ) := MeasureTheory.volume
  have hμ : μ.IsAddHaarMeasure :=
    Measure.isAddHaarMeasure_map MeasureTheory.volume e.toAddEquiv.toAddMonoidHom
      u.continuous e.surjective u.toHomeomorph.map_cocompact.le
  let c := Measure.addHaarScalarFactor μ ν
  have hc : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν
  have he : μ = c • ν := Measure.isAddLeftInvariant_eq_smul μ ν
  refine ⟨c,NNReal.coe_pos.mpr hc,fun f => ?_⟩
  calc
    _ = ∫ t, f t ∂μ := (integral_map_equiv v f).symm
    _ = _ := by rw [he,integral_smul_nnreal_measure,NNReal.smul_def,smul_eq_mul]

variable {E : Type} [AddCommGroup E] [Module ℝ E]

omit [Fintype I] [Fintype K] in
theorem reindex_linear (u : (I → ℝ) →ₗ[ℝ] E) (w : (K → ℝ) →ₗ[ℝ] E)
    (hu : Function.Injective u) (hw : Function.Injective w)
    (hr : LinearMap.range u = LinearMap.range w) :
    ∃ e : (I → ℝ) ≃ₗ[ℝ] (K → ℝ), ∀ t, u t = w (e t) := by
  let a := LinearEquiv.ofInjective u hu
  let b := LinearEquiv.ofInjective w hw
  let c := LinearEquiv.ofEq _ _ hr
  refine ⟨(a.trans c).trans b.symm,fun t => ?_⟩
  have he := congrArg Subtype.val (b.apply_symm_apply (c (a t)))
  exact he.symm

theorem linear_change (u : (I → ℝ) →ₗ[ℝ] E) (w : (K → ℝ) →ₗ[ℝ] E)
    (hu : Function.Injective u) (hw : Function.Injective w)
    (hr : LinearMap.range u = LinearMap.range w) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : E → ℝ, (∫ t, f (u t)) = c * ∫ t, f (w t) := by
  obtain ⟨e,he⟩ := reindex_linear u w hu hw hr
  obtain ⟨c,hc,h⟩ := haar_change e
  refine ⟨c,hc,fun f => ?_⟩
  simp_rw [he]
  exact h (fun x => f (w x))

end Exciton.Boreas.Vortex
