module

public import Exciton.SpeedDisk

/-! Winding bound with an additional factor of order one plus β times the weak hopping. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Weak
set_option backward.isDefEq.respectTransparency false

open Expansion
open scoped ComplexConjugate Kronecker
variable {X E Y : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    {g : Net X E} {Ω I T : Finset E} {m d n C Δ : ℕ} {U β b t x : ℝ} {A B : E → ℝ}
    {a : X → Y} {z : ℂ} {y : E → ℂ} {f f' : E → ℝ}


namespace Flexible
theorem control_current (hg : Proper g) (hm : m ≤ Fintype.card X)
    (hA : Twist Ω A) (hB : Twist Ω B) (hw : Flexible g Ω m U β (radius (2*Δ)) (cost (2*Δ)))
    (ht : 0 ≤ t) (ht' : ∀ i ∈ Ω, |g.amp i| ≤ t)
    (hz : ‖z‖ ≤ speedDisk Ω Δ β t) (i : E) (hi : i ∈ Ω) :
    Control (mixed (marked g m U β A B z Ω i)) Ω
      (gain Δ β t * (Real.exp 1 * Z g m U β 0 0)) (2 * Δ) := by
  have hz' := hz.trans (speedDisk_le Ω Δ β ht)
  refine hw.control (obs := fun y => y i • current g m β A B z i) hg hm
    (aperture m U hA hB ht ht' hz) (gain_nonneg Δ β ht) ?_ ?_
  · intro x j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  intro y hy
  apply ((current_disk g m β (hA.2 i hi) (hB.2 i hi) (hz'.trans (disk_le Ω))).smul _).mono
  exact mul_le_mul (hy i hi) (mul_le_mul_of_nonneg_left (ht' i hi) (by positivity))
    (by positivity) ((norm_nonneg _).trans (hy i hi))

theorem sum_disk (hg : Proper g) (hm : m ≤ Fintype.card X)
    (ha : Internal g a Ω) (hi : Incidence g a Ω Δ)
    (hA : Twist Ω A) (hB : Twist Ω B) (he : ExactOnSmall g a Ω A n)
    (hf : ExactOnSmall g a Ω B n) (hw : Flexible g Ω m U β (radius (2*Δ)) (cost (2*Δ)))
    (ht : 0 ≤ t) (ht' : ∀ i ∈ Ω, |g.amp i| ≤ t) (hz : ‖z‖ ≤ speedDisk Ω Δ β t) :
    ‖currentSum g m U β A B z‖ ≤
      Ω.card * (9 * (gain Δ β t * (Real.exp 1 * Z g m U β 0 0)) / 2 ^ n) := by
  rw [marked_full g m U β hA hB z]
  exact marked_bound (joins_symm g a) (marked_zero g m U β A B z Ω) (cancel_small ha he hf m U β z)
    (fun i _ => root_degree hi i) (control_current hg hm hA hB hw ht ht' hz)
    (mul_nonneg (gain_nonneg Δ β ht) (mul_nonneg (Real.exp_pos _).le (Z_pos g hm ..).le))

theorem response (hg : Proper g) (hm : m ≤ Fintype.card X) (hb : 0 < β)
    (ha : Internal g a Ω) (hi : Incidence g a Ω Δ)
    (hA : Twist Ω A) (hB : Twist Ω B) (he : ExactOnSmall g a Ω A n)
    (hf : ExactOnSmall g a Ω B n) (hw : Flexible g Ω m U β (radius (2*Δ)) (cost (2*Δ)))
    (ht : 0 ≤ t) (ht' : ∀ i ∈ Ω, |g.amp i| ≤ t) :
    |curvature g m U β A B| ≤ responseBound Δ n Ω.card t * (1+gain Δ β t) := by
  have hz := Z_pos g hm U β 0 0
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (speedDisk_pos Ω Δ β ht)
    (currentSum_diff g m U β A B).diffContOnCl
    (fun z h => sum_disk hg hm ha hi hA hB he hf hw ht ht'
      (by rw [Metric.mem_sphere,dist_zero_right] at h; exact h.le))
  rw [curvature_eq hg hm,abs_div,abs_div,abs_neg,abs_of_pos hz,abs_of_pos hb]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    ((Complex.abs_re_le_norm _).trans hc) hz.le) hb.le).trans ?_
  have h₁ := gain_nonneg Δ β ht
  have h₂ : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc
    _ ≤ Ω.card * (9 * (gain Δ β t * (3 * Z g m U β 0 0)) / 2 ^ n) /
        speedDisk Ω Δ β t / Z g m U β 0 0 / β := by have := speedDisk_pos Ω Δ β ht; gcongr
    _ = _ := by
      have h₃ : 0 < 1 + gain Δ β t := by positivity
      rw [speedDisk,div_div_eq_mul_div,disk,gain,abs_of_pos hb,responseBound]
      field_simp
      ring

end Flexible

end Exciton.Weak
