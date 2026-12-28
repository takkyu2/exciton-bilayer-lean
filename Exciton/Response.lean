module

public import Exciton.Exact

/-! Canonical curvatures decay exponentially in the minimum number of weak edges needed to wind. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Weak
open Expansion NormedSpace
open scoped Matrix.Norms.Operator

variable {X E Y : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    {g : Net X E} {a : X → Y} {Δ m n : ℕ} {β t : ℝ} {Ω : Finset E} {A B : E → ℝ} {z : ℂ}

def gain (Δ : ℕ) (β t : ℝ) := radius (2 * Δ) * (12 * |β| * t)
theorem gain_nonneg (Δ : ℕ) (β : ℝ) (ht : 0 ≤ t) : 0 ≤ gain Δ β t := by
  have hr : 0 < radius (2 * Δ) := by linarith [radius_gt (2 * Δ)]
  unfold gain
  positivity

theorem control_current (hg : Proper g) (hm : m ≤ Fintype.card X) (U : ℝ)
    (hA : Twist Ω A) (hB : Twist Ω B) (hw : Narrow g β Ω Δ)
    (ht : 0 ≤ t) (ht' : ∀ i ∈ Ω, |g.amp i| ≤ t)
    (hz : ‖z‖ ≤ disk Ω) (i : E) (hi : i ∈ Ω) :
    Control (mixed (marked g m U β A B z Ω i)) Ω
      (gain Δ β t * (Real.exp 1 * Z g m U β 0 0)) (2 * Δ) := by
  let _ := fixed_nonempty hm
  have hm₀ := matrix_disk m U hA hB hw hz
  rw [matrix_zero hg] at hm₀
  refine control_moment (obs := fun y => y i • current g m β A B z i)
    (H_scale g m U β 0 0) (Z_pos g hm U β 0 0).le hm₀
    (V := bond g m β A B z) ?_ (gain_nonneg Δ β ht) ?_ ?_
  · intro j hj
    exact (bond_disk g m β (hA.2 j hj) (hB.2 j hj) (hz.trans (disk_le Ω))).mono (hw j hj)
  · intro x j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  intro y hy
  apply ((current_disk g m β (hA.2 i hi) (hB.2 i hi) (hz.trans (disk_le Ω))).smul _).mono
  exact mul_le_mul (hy i hi) (mul_le_mul_of_nonneg_left (ht' i hi) (by positivity))
    (by positivity) ((norm_nonneg _).trans (hy i hi))

theorem sum_disk (hg : Proper g) (hm : m ≤ Fintype.card X) (U : ℝ)
    (ha : Internal g a Ω) (hi : Incidence g a Ω Δ)
    (hA : Twist Ω A) (hB : Twist Ω B) (he : ExactOnSmall g a Ω A n)
    (hf : ExactOnSmall g a Ω B n) (hw : Narrow g β Ω Δ)
    (ht : 0 ≤ t) (ht' : ∀ i ∈ Ω, |g.amp i| ≤ t) (hz : ‖z‖ ≤ disk Ω) :
    ‖currentSum g m U β A B z‖ ≤
      Ω.card * (9 * (gain Δ β t * (Real.exp 1 * Z g m U β 0 0)) / 2 ^ n) := by
  rw [marked_full g m U β hA hB z]
  exact marked_bound (joins_symm g a) (marked_zero g m U β A B z Ω) (cancel_small ha he hf m U β z)
    (fun i _ => root_degree hi i) (control_current hg hm U hA hB hw ht ht' hz)
    (mul_nonneg (gain_nonneg Δ β ht) (mul_nonneg (Real.exp_pos _).le (Z_pos g hm ..).le))

def responseBound (Δ n k : ℕ) (t : ℝ) : ℝ :=
  324 * radius (2 * Δ) * t * k * (k + 1 : ℝ) / 2 ^ n

theorem response (hg : Proper g) (hm : m ≤ Fintype.card X) (U : ℝ) (hb : 0 < β)
    (ha : Internal g a Ω) (hi : Incidence g a Ω Δ)
    (hA : Twist Ω A) (hB : Twist Ω B) (he : ExactOnSmall g a Ω A n)
    (hf : ExactOnSmall g a Ω B n) (hw : Narrow g β Ω Δ)
    (ht : 0 ≤ t) (ht' : ∀ i ∈ Ω, |g.amp i| ≤ t) :
    |curvature g m U β A B| ≤ responseBound Δ n Ω.card t := by
  have hz := Z_pos g hm U β 0 0
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (disk_pos Ω)
    (currentSum_diff g m U β A B).diffContOnCl
    (fun z h => sum_disk hg hm U ha hi hA hB he hf hw ht ht'
      (by rw [Metric.mem_sphere,dist_zero_right] at h; exact h.le))
  rw [curvature_eq hg hm,abs_div,abs_div,abs_neg,abs_of_pos hz,abs_of_pos hb]
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    ((Complex.abs_re_le_norm _).trans hc) hz.le) hb.le).trans ?_
  have h₁ := gain_nonneg Δ β ht
  have h₂ : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc
    _ ≤ Ω.card * (9 * (gain Δ β t * (3 * Z g m U β 0 0)) / 2 ^ n) /
        disk Ω / Z g m U β 0 0 / β := by have := disk_pos Ω; gcongr
    _ = _ := by
      rw [disk,gain,abs_of_pos hb,responseBound]
      field_simp
      ring

end Weak
end Exciton
