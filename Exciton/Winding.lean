module

public import Exciton.Vertical
public import Exciton.Moments
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! The angular mean of a logarithmic derivative is invariant along a zero-free homotopy. No branch of the logarithm is chosen. -/

@[expose] public section
noncomputable section
open Finset Filter Topology Real
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital
variable {J : Type} [Fintype J] {q : J → Q} {p : J → ℂ} {z : Source} {β C M : ℝ} {b s : Bool}
open Complex intervalIntegral

theorem solve_exp {f g : ℝ → ℂ} (hf : ∀ x, HasDerivAt f (g x * f x) x) (hg : Continuous g)
    (x : ℝ) : f x = f 0 * cexp (∫ t in (0:ℝ)..x, g t) := by
  let H := fun u => ∫ t in (0:ℝ)..u, g t
  have hd (t : ℝ) : HasDerivAt H (g t) t :=
    integral_hasDerivAt_right (hg.intervalIntegrable ..)
      (hg.stronglyMeasurableAtFilter ..) hg.continuousAt
  have he (t : ℝ) : HasDerivAt (fun u => f u * cexp (-H u)) 0 t := by
    have h := (hf t).fun_mul (hd t).neg.cexp
    convert h using 1
    ring
  have hc := is_const_of_deriv_eq_zero (fun t => (he t).differentiableAt)
    (fun t => (he t).deriv) x 0
  have h₀ : H 0 = 0 := by simp [H]
  rw [h₀,neg_zero,Complex.exp_zero,mul_one,Complex.exp_neg,← div_eq_mul_inv,
    div_eq_iff (Complex.exp_ne_zero _)] at hc
  exact hc

theorem periodic_series (q : J → Q) (p : J → ℂ) (b : Bool) (y : ℂ) :
    Function.Periodic (fun x => series q p (axes b x y)) (↑turn * I) := by
  intro x
  apply sum_congr rfl
  intro j _
  rw [couple_axes,couple_axes,add_mul,mul_comm (↑turn*I),Complex.exp_add,Complex.exp_add,
    exp_turn,mul_one,Complex.exp_add]

def contourMean (q : J → Q) (p : J → ℂ) (b : Bool) (y : ℂ) :=
  ∫ t in (0:ℝ)..turn, I * mean q p b (axes b (posLine 0 t) y)

theorem contour_zero {y : ℂ} :
    contourMean q p b y = 0 ↔ cyl (fun x => mean q p b (axes b x y)) 0 0 = 0 := by
  simp only [contourMean,integral_const_mul,mul_eq_zero,I_ne_zero,false_or,cyl,
    Int.cast_zero,neg_zero,zero_mul,Complex.exp_zero,one_mul,smul_eq_zero,
    one_div,inv_eq_zero,turn_ne]

theorem contour_discrete {y : ℂ} (hn : ∀ t, series q p (axes b (posLine 0 t) y) ≠ 0) :
    contourMean q p b y ∈ Set.range (fun n : ℤ => (n:ℂ)*(2*π*I)) := by
  let z := fun t => axes b (posLine 0 t) y
  let F := fun t => series q p (z t)
  let G := fun t => I * mean q p b (z t)
  have hd (t : ℝ) : HasDerivAt F (G t * F t) t := by
    have ht : HasDerivAt (posLine 0) I t := by
      have hh : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 t := by
        simpa using! (Complex.ofRealCLM.hasDerivAt (x := t))
      simpa only [posLine,one_mul] using! (hh.mul_const I).const_add ((↑(0:ℝ)):ℂ)
    have h := (series_deriv q p b (posLine 0 t) y).scomp t ht
    have hz : F t ≠ 0 := hn t
    rw [show G t * F t = I * total q p b (z t) by
      rw [show G t = I * (total q p b (z t) / F t) from rfl,
        mul_assoc,div_mul_cancel₀ _ hz]]
    exact h
  have hg : Continuous G := by
    unfold G mean
    refine continuous_const.mul (Continuous.div ?_ ?_ hn) <;>
      simp only [total,series,z,couple_axes,posLine] <;> fun_prop
  have hF : F turn = F 0 := by
    simpa [F,z,posLine] using periodic_series q p b y 0
  have h := solve_exp hd hg turn
  rw [hF] at h
  have he : cexp (contourMean q p b y) = 1 :=
    mul_left_cancel₀ (hn 0) (h.symm.trans (mul_one (F 0)).symm)
  obtain ⟨n,he⟩ := Complex.exp_eq_one_iff.mp he
  exact ⟨n,he.symm⟩

theorem contour_invariant {y : ℂ} (a : ℝ → J → ℂ) (ha : ∀ j, Continuous fun s => a s j)
    (hn : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t, series q (a s) (axes b (posLine 0 t) y) ≠ 0) :
    contourMean q (a 0) b y = contourMean q (a 1) b y := by
  let F := fun s => contourMean q (a s) b y
  let S := Set.Icc (0:ℝ) 1
  have hc : ContinuousOn F S := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (s : S) t => I * mean q (a s) b (axes b (posLine 0 t) y))
    simp only [mean]
    have hp (j : J) : Continuous fun x : S × ℝ => a x.1 j :=
      (ha j).comp (continuous_subtype_val.comp continuous_fst)
    refine continuous_const.mul (Continuous.div ?_ ?_ (fun x => hn _ x.1.property x.2)) <;>
      simp only [total,series,couple_axes,posLine] <;> fun_prop
  have hs : (F '' S).Countable := (Set.countable_range
    (fun n : ℤ => (n:ℂ)*(2*π*I))).mono (by
      rintro _ ⟨s,h,rfl⟩
      exact contour_discrete (hn s h))
  have ht := hs.isTotallyDisconnected (F '' S) (Set.Subset.refl _) (isPreconnected_Icc.image F hc)
  exact ht (Set.mem_image_of_mem F (Set.left_mem_Icc.mpr zero_le_one))
    (Set.mem_image_of_mem F (Set.right_mem_Icc.mpr zero_le_one))

end Exciton.Cold
