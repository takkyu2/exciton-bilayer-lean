module

public import Exciton.PhaseMean

/-! The actual logarithmic derivative along an angular ray and its real approximation. -/

@[expose] public section
noncomputable section
open Finset Filter Topology Real
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Complex
open scoped ComplexOrder ComplexConjugate

variable {J : Type} [Fintype J] {q : J → Q} {p : J → ℂ} {z : Source}
    {β M R r : ℝ} {b s : Bool} {x y : ℂ}
variable {u θ : Tilt} {t : ℝ}
open intervalIntegral

def velocitySum (q : J → Q) (p : J → ℂ) (u θ : Tilt) (t : ℝ) :=
  (θ false:ℂ) * I * mean q p false (path u θ t) +
    (θ true:ℂ) * I * mean q p true (path u θ t)

theorem path_deriv (u θ : Tilt) (t : ℝ) (b : Bool) :
    HasDerivAt (fun s => path u θ s b) ((θ b:ℂ)*I) t := by
  have hd := ((hasDerivAt_id' t).mul_const (θ b)).ofReal_comp
  simpa only [one_mul] using! (hd.mul_const I).const_add (u b:ℂ)

theorem ray_deriv (hn : series q p (path u θ t) ≠ 0) :
    HasDerivAt (fun s => series q p (path u θ s))
      (velocitySum q p u θ t * series q p (path u θ t)) t := by
  rw [velocitySum,mean,mean,add_mul,mul_assoc _ (_ / _),div_mul_cancel₀ _ hn,
    mul_assoc _ (_ / _),div_mul_cancel₀ _ hn]
  simp only [total,series,Finset.mul_sum,← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun j _ => ?_
  have h := ((path_deriv u θ t false).mul_const ((q j).1:ℂ)).fun_add
    ((path_deriv u θ t true).mul_const ((q j).2:ℂ))
  simp only [component,Orbital.read,ite_true,Bool.false_eq_true,ite_false,couple]
  convert h.cexp.mul_const (p j) using 1
  ring

theorem ray_cont (hn : ∀ t, series q p (path u θ t) ≠ 0) :
    Continuous (velocitySum q p u θ) := by
  have hm (b) : Continuous (fun t => mean q p b (path u θ t)) := by
    apply Continuous.div _ _ hn <;> simp only [total,series,path,couple,posLine] <;> fun_prop
  exact (continuous_const.mul (hm false)).add (continuous_const.mul (hm true))

theorem Window.along (h : Window q p β M) (hu : Saddle q p β u) (θ : Tilt) :
    ∀ t, series q p (path u θ t) ≠ 0 :=
  fun _ => h.entire _ (hu.strip (by linarith [h.beta]) θ _)

theorem Window.ray (h : Window q p β M) (hu : Saddle q p β u) (θ : Tilt) :
    series q p (path u θ 1) =
      series q p (atReal u) * cexp (∫ t in (0:ℝ)..1, velocitySum q p u θ t) := by
  have hn := h.along hu θ
  simpa only [path_zero] using solve_exp (f := fun t => series q p (path u θ t))
    (fun t => ray_deriv (hn t)) (ray_cont hn) 1

def force (k θ : Tilt) (t : ℝ) (b : Bool) : ℂ :=
  ↑(θ b * (k b * Real.sin (t * θ b)))

def drag (k θ : Tilt) (t : ℝ) := force k θ t false + force k θ t true

theorem drag_cont (k θ : Tilt) : Continuous (drag k θ) := by unfold drag force; fun_prop

theorem force_integral (k θ : Tilt) (b : Bool) :
    (∫ t in (0:ℝ)..1, force k θ t b) = ↑(k b * (1 - Real.cos (θ b))) := by
  let f := fun t : ℝ => k b * (1 - Real.cos (t * θ b))
  have hd (t : ℝ) : HasDerivAt (fun t => (f t:ℂ)) (force k θ t b) t := by
    have h := ((((hasDerivAt_id' t).mul_const (θ b)).cos.const_sub 1).const_mul (k b)).ofReal_comp
    unfold f force
    convert h using 1
    congr 1
    ring
  have hc : Continuous (fun t => force k θ t b) := by unfold force; fun_prop
  simpa [f] using integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun t _ => hd t) (hc.intervalIntegrable ..)

theorem drag_integral (k θ : Tilt) :
    (∫ t in (0:ℝ)..1, drag k θ t) = ↑(loss k θ) := by
  have hc (b : Bool) : Continuous (fun t => force k θ t b) := by unfold force; fun_prop
  rw [drag_def_aux,intervalIntegral.integral_add ((hc false).intervalIntegrable ..)
    ((hc true).intervalIntegrable ..),force_integral,force_integral,← ofReal_add]
  rfl
where
  drag_def_aux : drag k θ = fun t => force k θ t false + force k θ t true := rfl

theorem force_error (h : Window q p β M) (hu : Saddle q p β u)
    (θ : Tilt) (ht : t ∈ Set.Icc (0:ℝ) 1) (b : Bool) :
    ‖(θ b:ℂ) * I * mean q p b (path u θ t) + force (weightSum q p u) θ t b‖ ≤
      |θ b| * (2 * tiny β M * size θ) := by
  have he (a : ℂ) (x : ℝ) : θ b * I * a + (↑(θ b*x):ℂ) = θ b * I * (a - ↑x * I) := by
    rw [mul_sub,mul_mul_mul_comm _ I _ I,I_mul_I,mul_neg_one,sub_neg_eq_add,ofReal_mul]
  rw [force,he,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (phase_mean h hu θ ht b) (abs_nonneg _)

theorem speed_error (h : Window q p β M) (hu : Saddle q p β u)
    (θ : Tilt) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖velocitySum q p u θ t + drag (weightSum q p u) θ t‖ ≤ 2 * tiny β M * size θ ^ 2 := by
  rw [velocitySum,drag,add_add_add_comm]
  apply (norm_add_le ..).trans
  refine (add_le_add (force_error h hu θ ht false) (force_error h hu θ ht true)).trans_eq ?_
  unfold size
  ring

end Exciton.Cold
