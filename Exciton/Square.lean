module

public import Exciton.AngularLoss

/-! Two angular integrations. Halving both angles costs at most four in the integral of a nonnegative function. -/

@[expose] public section
noncomputable section
open Finset Filter Topology Real
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open intervalIntegral

def angles (x y : ℝ) : Tilt := fun b => if b then y else x
@[simp] theorem angles_f (x y : ℝ) : angles x y false = x := rfl
@[simp] theorem angles_t (x y : ℝ) : angles x y true = y := rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def rowInt (f : Tilt → E) (x : ℝ) := ∫ y in -π..π, f (angles x y)
def sqInt (f : Tilt → E) := ∫ x in -π..π, rowInt f x

theorem pi_order : -π ≤ π := by linarith [pi_pos]

theorem angles_cont : Continuous (Function.uncurry angles) := by
  refine continuous_pi fun a => ?_
  cases a
  · exact continuous_fst
  exact continuous_snd

theorem row_cont {f : Tilt → E} (hf : Continuous f) : Continuous (rowInt f) :=
  continuous_parametric_intervalIntegral_of_continuous' (μ := MeasureTheory.volume)
    (f := fun x y => f (angles x y)) (hf.comp angles_cont) _ _

omit [NormedSpace ℝ E] in
theorem section_cont {f : Tilt → E} (hf : Continuous f) (x : ℝ) :
    Continuous (fun y => f (angles x y)) :=
  hf.comp (angles_cont.comp (continuous_const.prodMk continuous_id))

theorem sqInt_add {f g : Tilt → E} (hf : Continuous f) (hg : Continuous g) :
    sqInt (fun u => f u + g u) = sqInt f + sqInt g := by
  have h (x) : rowInt (fun u => f u + g u) x = rowInt f x + rowInt g x :=
    intervalIntegral.integral_add ((section_cont hf x).intervalIntegrable ..)
      ((section_cont hg x).intervalIntegrable ..)
  unfold sqInt
  simp_rw [h]
  exact intervalIntegral.integral_add ((row_cont hf).intervalIntegrable ..)
    ((row_cont hg).intervalIntegrable ..)

theorem sqInt_mul (f : Tilt → ℝ) (c : ℝ) :
    sqInt (fun u => f u * c) = sqInt f * c := by
  simp only [sqInt,rowInt,integral_mul_const]

theorem sqInt_div (f : Tilt → ℝ) (c : ℝ) :
    sqInt (fun u => f u / c) = sqInt f / c := by
  simp only [div_eq_mul_inv,sqInt_mul]

theorem sqInt_re {f : Tilt → ℂ} (hf : Continuous f) :
    sqInt (fun u => (f u).re) = (sqInt f).re := by
  have h (x) : rowInt (fun u => (f u).re) x = (rowInt f x).re :=
    Complex.reCLM.intervalIntegral_comp_comm ((section_cont hf x).intervalIntegrable ..)
  unfold sqInt
  simp_rw [h]
  exact Complex.reCLM.intervalIntegral_comp_comm ((row_cont hf).intervalIntegrable ..)

theorem sqInt_norm {f : Tilt → ℂ} (hf : Continuous f) :
    ‖sqInt f‖ ≤ sqInt (fun u => ‖f u‖) := by
  exact (norm_integral_le_integral_norm pi_order).trans
    (intervalIntegral.integral_mono_on pi_order ((row_cont hf).norm.intervalIntegrable ..)
      ((row_cont hf.norm).intervalIntegrable ..)
      (fun _ _ => norm_integral_le_integral_norm pi_order))

theorem sqInt_mono {f g : Tilt → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ θ : Tilt, (∀ b, |θ b| ≤ π) → f θ ≤ g θ) : sqInt f ≤ sqInt g := by
  apply intervalIntegral.integral_mono_on pi_order ((row_cont hf).intervalIntegrable ..)
    ((row_cont hg).intervalIntegrable ..)
  intro x hx
  apply intervalIntegral.integral_mono_on pi_order ((section_cont hf x).intervalIntegrable ..)
    ((section_cont hg x).intervalIntegrable ..)
  intro y hy
  apply h
  intro b
  cases b
  · exact abs_le.mpr hx
  exact abs_le.mpr hy

theorem integrate_half {f : ℝ → ℝ} (hf : Continuous f) (hp : ∀ x, 0 ≤ f x) :
    (∫ x in -π..π, f (x/2)) ≤ 2 * ∫ x in -π..π, f x := by
  rw [integral_comp_div f (by norm_num : (2:ℝ) ≠ 0),smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact intervalIntegral.integral_mono_interval (by linarith [pi_pos])
    (by linarith [pi_pos]) (by linarith [pi_pos]) (Eventually.of_forall hp)
    (hf.intervalIntegrable ..)

theorem half_cont : Continuous half :=
  continuous_pi fun _ => (continuous_apply _).div_const _

theorem sqInt_half {f : Tilt → ℝ} (hf : Continuous f) (hp : ∀ θ, 0 ≤ f θ) :
    sqInt (fun θ => f (half θ)) ≤ 4 * sqInt f := by
  have hh (x : ℝ) : rowInt (fun θ => f (half θ)) x ≤ 2 * rowInt f (x/2) := by
    have he (y) : half (angles x y) = angles (x/2) (y/2) := by funext b; cases b <;> rfl
    simp only [rowInt,he]
    exact integrate_half (section_cont hf (x/2)) (fun y => hp _)
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := -π) (b := π)
    (f := rowInt (fun θ => f (half θ))) (g := fun x => 2 * rowInt f (x/2)) pi_order
    ((row_cont (hf.comp half_cont)).intervalIntegrable ..)
    ((show Continuous (fun x : ℝ => 2 * rowInt f (x/2)) from
      continuous_const.mul ((row_cont hf).comp (continuous_id.div_const 2))).intervalIntegrable ..)
    (fun x _ => hh x)
  have ho : ∀ x, 0 ≤ rowInt f x :=
    fun x => intervalIntegral.integral_nonneg pi_order (fun _ _ => hp _)
  have he := integrate_half (row_cont hf) ho
  rw [integral_const_mul] at h
  unfold sqInt
  linarith

end Exciton.Cold
