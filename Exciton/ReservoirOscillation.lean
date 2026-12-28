module

public import Exciton.ReservoirTransform
public import Exciton.AngularLoss

/-! Exact positive expression for the loss in modulus of a finite characteristic function. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Reservoir

open Filter Topology
variable {t u r s b c B a F L H K ε : ℝ} {n m k : ℕ} {z w : ℂ}

namespace Data
variable (D : Data)

open scoped ComplexConjugate

def wave (a t r : ℝ) := (a:ℂ) * Complex.exp (t*Complex.I*r)

theorem wave_pair (a b t r s : ℝ) :
    (wave a t r * conj (wave b t s)).re = a*b * Real.cos (t*(r-s)) := by
  have he : (t:ℂ)*Complex.I*r + conj (t*Complex.I*s) = (t*(r-s):ℝ)*Complex.I := by
    simp
    ring
  rw [wave,wave,map_mul,Complex.conj_ofReal,← Complex.exp_conj,mul_mul_mul_comm,
    ← Complex.exp_add,he,← Complex.ofReal_mul]
  simp [Complex.mul_re,Complex.exp_re]

theorem norm_char_sq (t u : ℝ) :
    ‖D.centeredExp t (u*Complex.I)‖^2 =
      ∑ i, ∑ j, D.prob t i * D.prob t j *
        Real.cos (u*(D.point i-D.point j)) := by
  let f : D.X → ℂ := fun i => wave (D.prob t i) u (D.diff t i)
  have hh : D.centeredExp t (u*Complex.I) = ∑ i, f i := rfl
  have ht (w : ℂ) : ‖w‖^2 = (w * conj w).re := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rw [ht,hh,map_sum,Finset.sum_mul,Complex.re_sum]
  simp only [Finset.mul_sum,Complex.re_sum,f,wave_pair,diff,sub_sub_sub_cancel_right]

def gap (t u : ℝ) (i j : D.X) := D.prob t i * D.prob t j *
  (1-Real.cos (u*(D.point i-D.point j)))

theorem gap_ge (t u : ℝ) (i j : D.X) : 0 ≤ D.gap t u i j :=
  mul_nonneg (mul_nonneg (D.prob_pos ..).le (D.prob_pos ..).le)
    (sub_nonneg.mpr (Real.cos_le_one _))

theorem gap_at (t u : ℝ) (i j : D.X) :
    D.gap t u i j ≤ 1-‖D.centeredExp t (u*Complex.I)‖^2 := by
  have he : 1-‖D.centeredExp t (u*Complex.I)‖^2 = ∑ i, ∑ j, D.gap t u i j := by
    rw [D.norm_char_sq]
    simp only [gap,mul_sub,mul_one,sum_sub_distrib,← Finset.mul_sum,D.sum_prob]
  rw [he]
  exact (single_le_sum (s:=univ) (f:=D.gap t u i)
    (fun k _ => D.gap_ge _ _ _ _) (mem_univ j)).trans
    (single_le_sum (f:=fun i => ∑ j, D.gap t u i j)
      (fun _ _ => sum_nonneg fun _ _ => D.gap_ge ..) (mem_univ i))

end Data

end Reservoir

end Exciton
