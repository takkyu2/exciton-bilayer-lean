module

public import Exciton.ReservoirArc

/-! Real exponential moments dominate the unshifted value and bound the whole vertical line. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Reservoir

open Filter Topology
open Coupled Desk Magnet
open scoped ComplexOrder ComplexConjugate
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E]
  {A : Mat X} {i j : X} {a t g v b u ε c : ℝ} {n : ℕ} {z : ℂ} {D : Data} {f : X → ℝ}
variable {T : Type} [Fintype T] {f₀ : T → Data} {δ : ℝ}

theorem Data.at_real (D : Data) (t x : ℝ) :
    D.centeredExp t x = ((∑ i, D.prob t i * Real.exp (x*D.diff t i):ℝ):ℂ) := by
  simp [centeredExp,Complex.ofReal_exp]

theorem Data.real_norm (D : Data) (t x : ℝ) :
    ‖D.centeredExp t x‖ = ∑ i, D.prob t i * Real.exp (x*D.diff t i) := by
  rw [D.at_real,Complex.norm_real,Real.norm_of_nonneg]
  exact sum_nonneg fun i _ => mul_nonneg (D.prob_pos t i).le (Real.exp_pos _).le

theorem Data.jensen (D : Data) (t x : ℝ) : 1 ≤ ‖D.centeredExp t x‖ := by
  rw [D.real_norm]
  refine le_trans ?_ (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (D.prob_pos t i).le)
  simp only [mul_add,mul_one,sum_add_distrib,D.sum_prob,mul_left_comm (D.prob t _) x,
    ← mul_sum,D.centered,mul_zero,zero_add,le_refl]

theorem Data.vertical_le (D : Data) (t : ℝ) (z : ℂ) :
    ‖D.centeredExp t z‖ ≤ ‖D.centeredExp t z.re‖ :=
  (D.norm_le t z).trans_eq (D.real_norm t z.re).symm

def bankPart (f : T → Data) (t : ℝ) (z : ℂ) := ∏ i, (f i).centeredExp t (z / width f t)

theorem separate (D : Data) (f : T → Data) (t : ℝ) (z : ℂ) :
    normalized D f t z = D.centeredExp t (z / width f t) * bankPart f t z := rfl

theorem bank_le (D : Data) (f : T → Data) (t : ℝ) (z : ℂ) :
    ‖bankPart f t z‖ ≤ ‖normalized D f t z.re‖ := by
  rw [separate,norm_mul,bankPart,bankPart,norm_prod,norm_prod]
  have he : ((z / (width f t:ℂ)).re:ℂ) = (z.re:ℂ)/width f t := by
    rw [Complex.div_ofReal_re,Complex.ofReal_div]
  rw [← he]
  exact (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => (f i).vertical_le ..)).trans
    (le_mul_of_one_le_left (by positivity) (D.jensen ..))

end Reservoir

end Exciton
