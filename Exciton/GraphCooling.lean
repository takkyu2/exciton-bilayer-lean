module

public import Exciton.SmallDisk
public import Exciton.GroundResponse

/-! The finite-temperature curvature converges to the derivative of the lowest eigenvalue on every connected graph. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace EdgeLimit

open Cold Weak Magnet Filter Topology Metric
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {g : Net X E}
    {m : ℕ} {U β c : ℝ} {A B : E → ℝ} {z : ℂ}

theorem near_limit (h : Connected g U) (hm : m ≤ Fintype.card X)
    (A B : E → ℝ) :
    (∀ᶠ x in 𝓝 (0:ℝ), DifferentiableAt ℝ (fun t : ℝ => groundEnergy g m U (t • A) (t • B)) x) ∧
    DifferentiableAt ℝ (deriv fun t : ℝ => groundEnergy g m U (t • A) (t • B)) 0 ∧
    Tendsto (fun β => curvature g m U β A B) atTop (𝓝 (groundCurvature g m U A B)) := by
  obtain ⟨c,hc,C,hC,ht⟩ := disk h hm A B
  let F := fun β t : ℝ => free g m U β ((t*c) • A) ((t*c) • B)
  let e := fun t : ℝ => groundEnergy g m U ((t*c) • A) ((t*c) • B)
  have hr : ∀ᶠ β : ℝ in atTop, (∀ x : ℝ, HasDerivAt (F β) (smallForce g m U c A B β x).re x) ∧
      DifferentiableOn ℂ (smallForce g m U c A B β) (closedBall 0 1) ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 → ‖smallForce g m U c A B β z‖ ≤ C*c := by
    filter_upwards [ht,eventually_gt_atTop (0:ℝ)] with β hβ hb
    have hz (z : ℂ) (h : ‖z‖ ≤ 1) := hβ (z*c)
      (by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
          exact mul_le_of_le_one_left hc.le h)
    refine ⟨small_real h hm hb c A B,fun z hmem => ?_,fun z hnorm => ?_⟩
    · exact (((hz z (by simpa using hmem)).1.comp z
        (differentiableAt_id.mul_const (c:ℂ))).mul_const _).differentiableWithinAt
    rw [smallForce,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc]
    exact mul_le_mul_of_nonneg_right (hz z hnorm).2 hc.le
  have hl := cold_derivatives (F:=F) (e:=e) _ (mul_nonneg hC hc.le) (fun _ => free_limit g hm U _ _) hr
  have hj := hl.1.scale c⁻¹
  have hs (t : ℝ) : t*c⁻¹*c = t := by field_simp
  simp only [e,hs] at hj
  refine ⟨?_,hj.2.1,?_⟩
  · have hu : ∀ᶠ x : ℝ in 𝓝 0, x*c⁻¹ ∈ innerInterval := by
      exact (show ContinuousAt (fun x : ℝ => x*c⁻¹) 0 by fun_prop).eventually
        (isOpen_Ioo.mem_nhds (show (0:ℝ)*c⁻¹ ∈ innerInterval by rw [zero_mul]; exact inner_zero))
    filter_upwards [hu] with x hx
    have hx' := (hl.1.1 _ hx).comp x (show DifferentiableAt ℝ (fun y => y*c⁻¹) x by fun_prop)
    simpa only [Function.comp_def,e,hs] using hx'
  have hl' := hl.2.const_mul (c⁻¹^2)
  rw [← hj.2.2] at hl'
  apply hl'.congr
  intro β
  unfold F
  rw [Torus.second_scale (free_smooth g hm U β A B),← mul_assoc,← mul_pow,inv_mul_cancel₀ hc.ne',
    one_pow,one_mul]
  rfl

theorem finite_limit (h : Connected g U) (hm : m ≤ Fintype.card X)
    (A B : E → ℝ) :
    DifferentiableAt ℝ (fun t : ℝ => groundEnergy g m U (t • A) (t • B)) 0 ∧
    DifferentiableAt ℝ (deriv fun t : ℝ => groundEnergy g m U (t • A) (t • B)) 0 ∧
    Tendsto (fun β => curvature g m U β A B) atTop (𝓝 (groundCurvature g m U A B)) := by
  have hs := near_limit h hm A B
  exact ⟨hs.1.self_of_nhds,hs.2⟩

end EdgeLimit

end Exciton
