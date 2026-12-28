module

public import Exciton.DiagonalTurn

/-! Curvature depends only on periods, at every canonical filling and temperature. -/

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

theorem turn_walk (m : ℕ) (u : X → ℝ) (g : Net X E) (A : E → ℝ) :
    turn m u (walk g m A ⊗ₖ 1) = walk g m (A + grad g u) ⊗ₖ (1:Mat (Fixed X m)) ∧
    turn m u (1 ⊗ₖ walk g m A) = (1:Mat (Fixed X m)) ⊗ₖ walk g m (A + grad g u) := by
  simp only [walk,kron_sum_left,kron_sum_right,map_sum,smul_kronecker,kronecker_smul,
    map_smul,turn_left,turn_right,smul_smul,grad,Pi.add_apply,step_weight,and_self]

theorem turn_H (hg : Proper g) (m : ℕ) (U : ℝ) (u : X → ℝ) (A : E → ℝ) :
    turn m u (H g m U A (-A)) = H g m U (A + grad g u) (-(A + grad g u)) := by
  have hl (B : E → ℝ) :
      kinetic g m B ⊗ₖ (1:Mat (Fixed X m)) =
        walk g m B ⊗ₖ 1 + (walk g m B ⊗ₖ (1:Mat (Fixed X m)))ᴴ := by
    simp [kinetic,add_kronecker,conjTranspose_kronecker]
  have hr (B : E → ℝ) :
      (1:Mat (Fixed X m)) ⊗ₖ kinetic g m B =
        1 ⊗ₖ walk g m B + ((1:Mat (Fixed X m)) ⊗ₖ walk g m B)ᴴ := by
    simp [kinetic,kronecker_add,conjTranspose_kronecker]
  have hP (x : X) : turn m u (O m x x ⊗ₖ O m x x) = O m x x ⊗ₖ O m x x := by
    rw [O_diag,diagonal_kronecker_diagonal,turn_diag]
  have ho : turn m u 1 = 1 := by
    ext i j
    by_cases he : i = j
    · subst j
      simp [turn_apply,weight]
    simp [turn_apply,he]
  have hs (M) : turn m u (U • M) = U • turn m u M := by
    rw [← Complex.coe_smul,map_smul,Complex.coe_smul]
  rw [H_pair hg,H_pair hg]
  simp only [neg_neg,hl,hr,map_add,map_sub,map_neg,turn_adj,(turn_walk m u g A).1,
    (turn_walk m u g A).2,hs,map_smul,ho,map_sum,hP]


theorem turn_free (hg : Proper g) (m : ℕ) (U β : ℝ) (u : X → ℝ) (A : E → ℝ) :
    free g m U β (A + grad g u) (-(A + grad g u)) = free g m U β A (-A) := by
  have hs (M) : (-β) • turn m u M = turn m u ((-β) • M) := by
    rw [← Complex.coe_smul,← map_smul,Complex.coe_smul]
  unfold free Z heat
  rw [← turn_H hg,hs,turn_trace]

theorem turn_curve (hg : Proper g) (m : ℕ) (U β : ℝ) (u : X → ℝ) (A : E → ℝ) :
    curvature g m U β (A + grad g u) (-(A + grad g u)) = curvature g m U β A (-A) := by
  have hs (s : ℝ) : s • grad g u = grad g (s • u) := by
    ext e
    simp [grad,mul_sub]
  simp only [curvature,smul_add,smul_neg,hs,turn_free hg]


end SoftTwist

end Exciton
