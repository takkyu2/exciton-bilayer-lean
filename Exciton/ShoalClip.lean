module

public import Exciton.ReefMark

/-! Transport an exact continuous value on a subset while controlling its deviation elsewhere. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate ComplexOrder
namespace Exciton.Glide
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

def constrain (r : ℝ) (a b : ℂ) : ℂ :=
  a + (r / max r ‖b-a‖:ℝ) * (b-a)

theorem constrain_exact (hr : 0 < r) (h : ‖z-w‖ ≤ r) : constrain r w z = z := by
  simp [constrain,max_eq_left h,hr.ne']

theorem constrain_bound (hr : 0 < r) (w z : ℂ) : ‖constrain r w z - w‖ ≤ r := by
  have hp : 0 < max r ‖z-w‖ := hr.trans_le (le_max_left ..)
  rw [constrain,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (by positivity),div_mul_eq_mul_div,div_le_iff₀ hp]
  exact mul_le_mul_of_nonneg_left (le_max_right ..) hr.le

theorem constrain_cont {X : Type} [TopologicalSpace X] {a b : X → ℂ}
    (hr : 0 < r) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => constrain r (a x) (b x)) := by
  unfold constrain
  exact ha.add ((Complex.continuous_ofReal.comp
    (continuous_const.div (continuous_const.max (hb.sub ha).norm) (fun x =>
      (hr.trans_le (le_max_left ..)).ne'))).mul (hb.sub ha))

end Exciton.Glide
