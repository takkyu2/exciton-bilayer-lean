module

public import Exciton.HeatGrowth

/-! Charge-independent separation of an arbitrary pair of complementary subspaces. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    {A B C P Q R S : Mat I} {D : Mat J} {W : Matrix I J ℂ} {G : Mat K}
    {Y : Matrix K L ℂ} {γ ρ : ℝ}

open scoped MatrixOrder
open intervalIntegral
variable {a b c t : ℝ}

structure Separated (H P Q : Mat I) (a : ℝ) : Prop where
  sum : P + Q = 1
  proj : P * P = P
  herm : P.IsHermitian
  left : H * P = 0
  right : P * H = 0
  pos : 0 < a
  loss : symmPart H ≤ (-a) • Q

variable {H : Mat I}

theorem project_bound (hp : P * P = P) (hq : P.IsHermitian) : ‖P‖ ≤ 1 := by
  have he := l2_opNorm_conjTranspose_mul_self P
  rw [hq.eq,hp] at he
  nlinarith

theorem Separated.q (hs : Separated H P Q a) : Q = 1-P :=
  eq_sub_of_add_eq (by rw [add_comm,hs.sum])

theorem Separated.adj (hs : Separated H P Q a) : Q.IsHermitian := by
  rw [hs.q,IsHermitian,conjTranspose_sub,conjTranspose_one,hs.herm.eq]

theorem Separated.sq (hs : Separated H P Q a) : Q*Q = Q := by
  rw [hs.q,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hs.proj,sub_self,sub_zero]

theorem Separated.norm (hs : Separated H P Q a) : ‖Q‖ ≤ 1 :=
  project_bound hs.sq hs.adj

theorem Separated.ge (hs : Separated H P Q a) : 0 ≤ Q := by
  have ht := (posSemidef_conjTranspose_mul_self Q).nonneg
  rwa [hs.adj.eq,hs.sq] at ht

theorem Separated.growth (hs : Separated H P Q a) : Growth H 0 := by
  rw [Growth,zero_smul]
  exact hs.loss.trans (smul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.pos.le) hs.ge)

theorem Separated.full (hs : Separated H P Q a) : Growth (H+(-a) • P) (-a) := by
  have ht : symmPart P = P := by rw [symmPart,hs.herm.eq]; module
  rw [Growth,symm_add,symm_real,ht]
  refine (add_le_add hs.loss le_rfl).trans ?_
  rw [← smul_add]
  simp [hs.sum,add_comm Q P]

theorem Separated.q_right (hs : Separated H P Q a) (B : Mat I) :
    (H+B)*Q-Q*(H+(-a) • P) = B*Q := by
  rw [hs.q,Matrix.add_mul,Matrix.mul_sub,Matrix.mul_one,hs.left,sub_zero,Matrix.sub_mul,
    Matrix.one_mul,Matrix.mul_add,hs.right,Matrix.mul_smul,hs.proj]
  abel

theorem Separated.p_left (hs : Separated H P Q a) (B : Mat I) :
    (H+B)*P-P*(P*B*P) = Q*B*P := by
  rw [hs.q,Matrix.add_mul,hs.left,zero_add,Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul,
    ← Matrix.mul_assoc P,← Matrix.mul_assoc P,hs.proj]


end Virtual

end Exciton
