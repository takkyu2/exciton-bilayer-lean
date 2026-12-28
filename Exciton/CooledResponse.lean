module

public import Exciton.LimitDeriv

/-! Twice interchanging the low-temperature limit with a derivative. The holomorphic observable is the first derivative of the finite-temperature free energy. -/

@[expose] public section
noncomputable section
open Finset Filter Topology Real
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Metric

variable {f : ℂ → ℂ} {z : ℂ} {C : ℝ}

theorem cauchy_step {R : ℝ} (hf : DifferentiableOn ℂ f (ball 0 R))
    (hb : ∀ w ∈ ball (0:ℂ) R, ‖f w‖ ≤ C) (hz : ‖z‖ + 1/4 < R) :
    ‖deriv f z‖ ≤ 4*C := by
  have hs : closedBall z (1/4) ⊆ ball (0:ℂ) R := by
    apply closedBall_subset_ball'
    rw [dist_zero_right,add_comm]
    exact hz
  exact (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ) < 1/4)
    (hf.diffContOnCl_ball hs) fun w hw => hb w (hs (sphere_subset_closedBall hw))).trans_eq
    (by ring)

theorem current_derivatives (hf : DifferentiableOn ℂ f (closedBall 0 1))
    (hb : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖f w‖ ≤ C) {x : ℝ} (hx : x ∈ innerInterval) :
    HasDerivAt (fun y : ℝ => (f y).re) (deriv f x).re x ∧
    HasDerivAt (fun y : ℝ => (deriv f y).re) (deriv (deriv f) x).re x ∧
    ‖(f x).re‖ ≤ C ∧ ‖(deriv f x).re‖ ≤ 4*C ∧ ‖(deriv (deriv f) x).re‖ ≤ 16*C := by
  have hz : ‖(x:ℂ)‖ < 1/4 := by rw [Complex.norm_real,Real.norm_eq_abs]; exact abs_lt.mpr hx
  have hw : (x:ℂ) ∈ ball (0:ℂ) 1 := mem_ball.mpr (by rw [dist_zero_right]; linarith)
  have h₁ := hf.mono ball_subset_closedBall
  have h₂ := h₁.deriv isOpen_ball
  have he (w : ℂ) (h : w ∈ ball (0:ℂ) 1) := hb w (by simpa using ball_subset_closedBall h)
  have he' (w : ℂ) (h : w ∈ ball (0:ℂ) (3/4)) : ‖deriv f w‖ ≤ 4*C := by
    rw [mem_ball,dist_zero_right] at h
    exact cauchy_step h₁ he (by linarith)
  refine ⟨(h₁.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.real_of_complex,
    (h₂.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.real_of_complex,?_,?_,?_⟩
  · exact (Complex.abs_re_le_norm _).trans (he _ hw)
  · exact (Complex.abs_re_le_norm _).trans (he' _ (by rw [mem_ball,dist_zero_right]; linarith))
  exact (Complex.abs_re_le_norm _).trans
    ((cauchy_step (h₂.mono (ball_subset_ball (by norm_num))) he' (by linarith)).trans_eq
      (by ring))

def twice (e : ℝ → ℝ) :=
  (∀ x ∈ innerInterval, DifferentiableAt ℝ e x) ∧ DifferentiableAt ℝ (deriv e) 0

theorem inner_zero : 0 ∈ innerInterval := by unfold innerInterval; norm_num

theorem cold_derivatives {F : ℝ → ℝ → ℝ} {e : ℝ → ℝ} (r : ℝ → ℂ → ℂ)
    (hc : 0 ≤ C) (hl : ∀ x, Tendsto (fun β => F β x) atTop (𝓝 (e x)))
    (hr : ∀ᶠ β in atTop, (∀ x : ℝ, HasDerivAt (F β) (r β x).re x) ∧
      DifferentiableOn ℂ (r β) (closedBall 0 1) ∧ ∀ w : ℂ, ‖w‖ ≤ 1 → ‖r β w‖ ≤ C) :
    twice e ∧ Tendsto (fun β => deriv (deriv (F β)) 0) atTop (𝓝 (deriv (deriv e) 0)) := by
  let g (β x : ℝ) := (r β x).re
  let j (β x : ℝ) := (deriv (r β) x).re
  let l (β x : ℝ) := (deriv (deriv (r β)) x).re
  have h₁ (x) (hx : x ∈ innerInterval) :=
    local_deriv_limit (G := g) (J := j) (C := C) (D := 4*C) hx (fun y _ => hl y) (by positivity)
      (hr.mono fun β h z hz => by
        obtain ⟨hd,_,a,b,_⟩ := current_derivatives h.2.1 h.2.2 hz
        exact ⟨h.1 z,hd,a,b⟩)
  have h₂ := local_deriv_limit (F := g) (G := j) (J := l) (C := 4*C) (D := 16*C)
    inner_zero (fun y hy => (h₁ y hy).2) (by positivity)
    (hr.mono fun β h z hz => by
      obtain ⟨hd,hd',_,a,b⟩ := current_derivatives h.2.1 h.2.2 hz
      exact ⟨hd,hd',a,b⟩)
  refine ⟨⟨fun x hx => (h₁ x hx).1,h₂.1⟩,h₂.2.congr' ?_⟩
  filter_upwards [hr] with β h
  have he : deriv (F β) = g β := funext fun x => (h.1 x).deriv
  rw [he]
  exact (current_derivatives h.2.1 h.2.2 inner_zero).1.deriv.symm

theorem twice.scale {e : ℝ → ℝ} (ht : twice e) (b : ℝ) :
    DifferentiableAt ℝ (fun t : ℝ => e (t*b)) 0 ∧
    DifferentiableAt ℝ (deriv (fun t : ℝ => e (t*b))) 0 ∧
    deriv (deriv (fun t : ℝ => e (t*b))) 0 = b^2 * deriv (deriv e) 0 := by
  have h (x : ℝ) : HasDerivAt (fun y => y*b) b x := by
    simpa only [one_mul] using (hasDerivAt_id' x).mul_const b
  have h₀ : 0*b ∈ innerInterval := (zero_mul b).symm ▸ inner_zero
  have he : deriv (fun t : ℝ => e (t*b)) =ᶠ[𝓝 0] fun t => deriv e (t*b)*b := by
    filter_upwards [(h 0).continuousAt.eventually (isOpen_Ioo.mem_nhds h₀)] with x hx
    exact ((ht.1 _ hx).hasDerivAt.comp x (h x)).deriv
  have hd : DifferentiableAt ℝ (deriv e) (0*b) := by rw [zero_mul]; exact ht.2
  have hr := ((hd.hasDerivAt.comp 0 (h 0)).mul_const b).congr_of_eventuallyEq he
  refine ⟨((ht.1 _ h₀).hasDerivAt.comp 0 (h 0)).differentiableAt,hr.differentiableAt,?_⟩
  rw [hr.deriv]
  simp only [zero_mul]
  ring

end Exciton.Cold
