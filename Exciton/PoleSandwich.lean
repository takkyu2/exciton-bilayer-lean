module

public import Exciton.PoleOcc

/-! Lift compressed one-species creations to a real return coefficient of the two-species Hamiltonian. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Fermi

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {X I J E : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype E] {g : Net X E} {L : Finset X}
    {x y z : X} {U t b γ a : ℝ} {A B C P : Mat I} {K M N : Mat (Finset X)} {H : Mat (Fock X)}

variable {W D T S R Y V F : Mat I} {c r ε : ℝ}


def twice (A : Mat I) := channel A A

omit [DecidableEq I] in
theorem twice_cut (ha : Cut A) : Cut (twice A) := by
  constructor
  · rw [IsHermitian,twice,channel_adjoint,ha.adj.eq]
  rw [twice,channel_mul,ha.square]

omit [DecidableEq I] in
theorem twice_mul (A B : Mat I) : twice A * twice B = twice (A*B) := channel_mul ..

theorem twice_comm (hc : Commute P A) : Commute (twice P) (liftField A) := by
  show _ * _ = _ * _
  simp only [twice,liftField,Matrix.mul_add,Matrix.add_mul,channel_mul,hc.eq,Matrix.mul_one,
    Matrix.one_mul]

theorem twice_projection (hp : Cut P) (hc : P*A*P = B*P) :
    twice P * liftField A * twice P = liftField B * twice P := by
  simp only [twice,liftField,Matrix.mul_add,Matrix.add_mul,channel_mul,hc,Matrix.mul_one,
    Matrix.one_mul,hp.square]

theorem twice_zero (ha : A*B = 0) : liftField A * twice B = 0 := by
  simp only [twice,liftField,Matrix.add_mul,channel_mul,ha,channel_zero_l,channel_zero_r,zero_add]

theorem twice_return {z : ℂ} (ha : A*B = 0) (hc : A*Cᴴ*B = z • B) :
    liftField A * (liftField C)ᴴ * twice B = (2*z.re) • twice B := by
  have he : z + conj z = ((2*z.re:ℝ):ℂ) := by
    apply Complex.ext <;> simp
    ring
  rw [lift_adj]
  simp only [twice,liftField,Matrix.add_mul,Matrix.mul_add,channel_mul,Matrix.one_mul,
    Matrix.mul_one,hc,ha,channel_zero_l,channel_zero_r,zero_add,add_zero,channel_left,
    channel_right,← add_smul,he,Complex.coe_smul]

omit [DecidableEq I] in
theorem cut_return (hp : Cut P) (ht : P*T = T) (hw : P*W*P = A*P)
    (hv : P*V*P = B*P) (hc : Commute P B) :
    P*W*T*D = A*T*D ∧ P*Vᴴ*T*D = Bᴴ*T*D := by
  have he : P*Vᴴ*P = Bᴴ*P := by
    rw [← hc.eq] at hv
    simpa only [conjTranspose_mul,hp.adj.eq,Matrix.mul_assoc] using congrArg Matrix.conjTranspose hv
  constructor
  · calc
      _ = P*W*P*T*D := by rw [Matrix.mul_assoc _ P T,ht]
      _ = _ := by rw [hw,Matrix.mul_assoc A P T,ht]
  calc
    _ = P*Vᴴ*P*T*D := by rw [Matrix.mul_assoc _ P T,ht]
    _ = _ := by rw [he,Matrix.mul_assoc Bᴴ P T,ht]

end Fermi

end Exciton
