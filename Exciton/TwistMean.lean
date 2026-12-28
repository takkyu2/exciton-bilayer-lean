module

public import Exciton.RealGauge

/-! The cosine change of real hopping strengths bounds a counterflow partition from below. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace SoftTwist

open scoped ComplexOrder ComplexConjugate Kronecker
open Embed Layout
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {g : Net X E}
    {m : ℕ} {U β : ℝ} {x y : X}
open Defect Thermal Circuit

def twistWeights (g : Net X E) (A : E → ℝ) := dial g (fun e => Real.cos (A e))

theorem opposite_walk (g : Net X E) (m : ℕ) (A : E → ℝ) :
    walk g m A + walk g m (-A) =
      walk (twistWeights g A) m 0 + walk (twistWeights g A) m 0 := by
  unfold walk
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  simp only [twistWeights,dial,← add_smul]
  congr 1
  simp only [weight,Pi.neg_apply,Pi.zero_apply,Complex.ofReal_mul,Complex.ofReal_zero,
    Complex.ofReal_neg,Complex.ofReal_cos,zero_mul,Complex.exp_zero,mul_one,
    Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
  ring

theorem opposite_kinetic (g : Net X E) (m : ℕ) (A : E → ℝ) :
    kinetic g m A + kinetic g m (-A) =
      kinetic (twistWeights g A) m 0 + kinetic (twistWeights g A) m 0 := by
  unfold kinetic
  rw [add_add_add_comm,← conjTranspose_add,opposite_walk,conjTranspose_add]
  abel

theorem opposite_H (hg : Proper g) (m : ℕ) (U : ℝ) (A : E → ℝ) :
    H g m U A (-A) + H g m U (-A) (-(-A)) =
      H (twistWeights g A) m U 0 0 + H (twistWeights g A) m U 0 0 := by
  let V := U • ((m:ℂ) • (1 : Mat (Sector X m)) - ∑ x : X, O m x x ⊗ₖ O m x x)
  have h (R Y : Mat (Fixed X m)) :
      (-(R ⊗ₖ 1) - (1 ⊗ₖ R) + V) + (-(Y ⊗ₖ 1) - (1 ⊗ₖ Y) + V) =
      -((R + Y) ⊗ₖ 1) - 1 ⊗ₖ (R+Y) + (V + V) := by
    rw [add_kronecker,kronecker_add]
    abel
  rw [H_pair hg,H_pair hg,H_pair (g:=twistWeights g A) hg,neg_neg,neg_zero,h,h,opposite_kinetic]

theorem mean_trace {I : Type} [Fintype I] [DecidableEq I] {M N P : Mat I}
    (hm : M.IsHermitian) (hn : N.IsHermitian) (hp : P.IsHermitian)
    (he : M + N = P + P) (ht : (exp M).trace.re = (exp N).trace.re) :
    (exp P).trace.re ≤ (exp M).trace.re := by
  have a := peierls hp hm (show Cut 1 from ⟨isHermitian_one,mul_one _⟩) (Commute.one_right _) 0
  have b := peierls hp hn (show Cut 1 from ⟨isHermitian_one,mul_one _⟩) (Commute.one_right _) 0
  have h := add_le_add a b
  rw [add_add_add_comm,← map_add,sub_add_sub_comm,he,sub_self,map_zero] at h
  simp only [massOf,mul_one,Real.exp_zero,add_zero,one_mul,← ht] at h
  linarith

theorem weaker (hg : Proper g) (m : ℕ) (U β : ℝ) (A : E → ℝ) :
    Z (twistWeights g A) m U β 0 0 ≤ Z g m U β A (-A) := by
  have h := (Z_even hg m U β A (-A)).symm
  exact mean_trace (H_scale g m U β A (-A)) (H_scale g m U β (-A) (-(-A)))
    (H_scale (twistWeights g A) m U β 0 0)
    (by rw [← smul_add,← smul_add,opposite_H hg]) h

end SoftTwist

end Exciton
