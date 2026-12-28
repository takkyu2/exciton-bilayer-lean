module

public import Exciton.GlazeAverage

/-! Uniform integrable envelopes for linear and quadratic growth under Gaussian tails. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

open MeasureTheory

variable {p f g h k : ℝ → ℝ} {b : ℝ}

variable {E : Type} [NormedAddCommGroup E] {K D : ℝ} {F : ℝ → E}

def glass (t : ℝ) := 1+|t|
def bell (t : ℝ) := Real.exp (-(1/8:ℝ)*t^2)
def hood (t : ℝ) := (glass t)^2*bell t

theorem glass_one (t : ℝ) : 1 ≤ glass t := by unfold glass; simp
theorem glass_nn (t : ℝ) : 0 ≤ glass t := le_trans zero_le_one (glass_one t)
theorem glass_abs (t : ℝ) : |t| ≤ glass t := le_add_of_nonneg_left zero_le_one
theorem glass_sq (t : ℝ) : glass t ≤ glass t ^ 2 := by
  nlinarith [glass_one t]
theorem bell_pos (t : ℝ) : 0 < bell t := Real.exp_pos _
theorem hood_finite : Integrable hood := by
  have h₀ : Integrable bell := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/8)
  have h₂ : Integrable (fun t : ℝ => t^2*bell t) := by
    simpa only [bell,Real.rpow_natCast] using
      (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/8)
        (s:=((2:ℕ):ℝ)) (by norm_num))
  refine (h₀.add h₂ |>.const_mul 2).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
  · unfold hood glass bell
    exact (by fun_prop : Continuous (fun t : ℝ =>
      (1+|t|)^2 * Real.exp (-(1/8:ℝ)*t^2))).aestronglyMeasurable
  change ‖(1+|t|)^2*bell t‖ ≤ 2*(bell t + t^2*bell t)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (bell_pos t).le)]
  have hh : (1+|t|)^2 ≤ 2*(1+t^2) := by nlinarith [sq_abs t,sq_nonneg (1-|t|)]
  convert mul_le_mul_of_nonneg_right hh (bell_pos t).le using 1
  ring

theorem hood_bound {r : ℝ} {z : E} (hk : 0 ≤ K) (t : ℝ)
    (hp : |r| ≤ K*bell t) (hz : ‖z‖ ≤ D*glass t^2) [NormedSpace ℝ E] :
    ‖r • z‖ ≤ (K*D)*hood t := by
  rw [norm_smul,Real.norm_eq_abs]
  convert mul_le_mul hp hz (norm_nonneg _) (mul_nonneg hk (bell_pos t).le) using 1
  unfold hood
  ring

structure Slow (F : ℝ → E) : Prop where
  cont : Continuous F
  bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ t, ‖F t‖ ≤ K*glass t

structure Tail (p : ℝ → ℝ) : Prop where
  cont : Continuous p
  bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ t, |p t| ≤ K*bell t

theorem Slow.weak (hf : Continuous F) (h : ∀ t, ‖F t‖ ≤ K) (hk : 0 ≤ K) : Slow F :=
  ⟨hf,K,hk,fun t => (h t).trans (le_mul_of_one_le_right hk (glass_one t))⟩

theorem Slow.param : Slow (fun t : ℝ => t) := by
  refine ⟨continuous_id,1,zero_le_one,fun t => ?_⟩
  rw [one_mul,Real.norm_eq_abs]
  exact glass_abs _

theorem Slow.plus {G : ℝ → E} (hf : Slow F) (hg : Slow G) :
    Slow (fun t => F t+G t) := by
  obtain ⟨a,ha,h₁⟩ := hf.bound
  obtain ⟨b,hb,h₂⟩ := hg.bound
  refine ⟨hf.cont.add hg.cont,a+b,add_nonneg ha hb,fun t => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h₁ t) (h₂ t))

theorem Slow.test [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hf : Slow F) (T : E →ₗ[ℝ] ℝ) : Slow (fun t => T (F t)) := by
  obtain ⟨a,ha,h₁⟩ := hf.bound
  let L := LinearMap.toContinuousLinearMap T
  refine ⟨T.continuous_of_finiteDimensional.comp hf.cont,‖L‖*a,by positivity,fun t => ?_⟩
  rw [mul_assoc]
  exact (L.le_opNorm (F t)).trans (mul_le_mul_of_nonneg_left (h₁ t) (norm_nonneg _))

theorem Tail.envelope [NormedSpace ℝ E] (hp : Tail p) (hF : Continuous F)
    (h : ∀ t, ‖F t‖ ≤ D*glass t^2) :
    Integrable (fun t => p t • F t) := by
  obtain ⟨a,ha,h₁⟩ := hp.bound
  exact (hood_finite.const_mul (a*D)).mono' (hp.cont.smul hF).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => hood_bound ha t (h₁ t) (h t))

theorem Tail.integrable [NormedSpace ℝ E] (hp : Tail p) (hf : Slow F) :
    Integrable (fun t => p t • F t) := by
  obtain ⟨a,ha,h₁⟩ := hf.bound
  exact hp.envelope hf.cont fun t =>
    (h₁ t).trans (mul_le_mul_of_nonneg_left (glass_sq t) ha)

theorem Tail.times [NormedSpace ℝ E] (hp : Tail p) (hf : Slow f) (hF : Slow F) :
    Integrable (fun t => p t • (f t • F t)) := by
  obtain ⟨a,ha,h₁⟩ := hf.bound
  obtain ⟨b,hb,h₂⟩ := hF.bound
  refine hp.envelope (D:=a*b) (hf.cont.smul hF.cont) fun t => ?_
  rw [norm_smul,sq,mul_mul_mul_comm a b]
  exact mul_le_mul (h₁ t) (h₂ t) (norm_nonneg _) (mul_nonneg ha (glass_nn _))

theorem Tail.joint (hp : Tail p) (hf : Slow f) (hg : Slow g) : Joint p f g :=
  ⟨hp.integrable hf,hp.integrable hg,hp.times hf hg⟩

theorem Tail.finite (hp : Tail p) : Integrable p := by
  have hl : Slow (fun _ : ℝ => (1:ℝ)) := Slow.weak continuous_const
    (fun _ => le_rfl) (norm_nonneg _)
  simpa only [smul_eq_mul,mul_one] using hp.integrable hl

end Exciton.Glaze
