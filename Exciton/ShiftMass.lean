module

public import Exciton.TraceChange

/-! Transfer of trace weight between exact particle sectors. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Defect

open Embed Weak Virtual Circuit
open scoped ComplexOrder ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B C D P Q S : Mat I} {W : Matrix I J ℂ} {a b c d t : ℝ}

variable {P' B' D' : Mat J} {γ δ : ℝ}
open scoped MatrixOrder
variable {G F H R : Mat I} {x y z : ℝ}
open Cold

theorem shift_mass (ha : A.IsHermitian) (hp : Cut P) (hq : Cut Q)
    (hc : Commute A P) (hr : ‖R‖ ≤ 1) (hs : Q*(R*P) = R*P)
    (hb : ‖A*R - R*A‖ ≤ b) (x : ℝ) :
    (1+x) * massOf (P * (Rᴴ * R) * P) A ≤
      Real.exp x * massOf Q A + b * massOf P A := by
  have hn : ‖R*P‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hr).trans hp.norm_le)
  have hk : ‖Rᴴ * (A*R-R*A)‖ ≤ b := by
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans hb)
    rwa [show Rᴴ = star R from rfl,norm_star]
  have hh := (thermal_tangent ha (R*P) x).trans
    (mul_le_mul_of_nonneg_left (mass_range ha hq hn hs) (Real.exp_pos x).le)
  have he : A*(R*P) - R*P*A = (A*R - R*A)*P := by
    rw [Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,hc.eq]
  rw [he,conjTranspose_mul,hp.adj.eq] at hh
  have hl := mass_norm ha hp hk
  simp only [Matrix.mul_assoc] at hh hl ⊢
  linarith only [hh,hl]

end Defect

end Exciton
