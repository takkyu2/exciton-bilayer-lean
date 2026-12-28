module

public import Exciton.PoleSandwich
public import Exciton.PoleEstimate

/-! Reduce the test equations to their action on a doubly compressed sector. -/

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


omit [DecidableEq I] in
theorem solve_test (hp : Cut P) (hw : P*W*P = A*P) (hv : P*V*P = B*P) (hc : Commute P B)
    (ht : Commute P T) (hs : A*T*(P*S) = B*(P*S)) (hx : Bᴴ*T*(P*S) = a • (P*S)) :
    Test P W S V (T*P) a := by
  have he : P * (T*P) = T*P := by rw [← Matrix.mul_assoc,ht.eq,Matrix.mul_assoc,hp.square]
  obtain ⟨hk,hl⟩ := cut_return (D:=P*S) hp he hw hv hc
  have hi : P*(P*S) = P*S := by rw [← Matrix.mul_assoc,hp.square]
  rw [Matrix.mul_assoc A (T*P),Matrix.mul_assoc T P,hi,← Matrix.mul_assoc A T] at hk
  rw [Matrix.mul_assoc Bᴴ (T*P),Matrix.mul_assoc T P,hi,← Matrix.mul_assoc Bᴴ T] at hl
  refine ⟨he,?_,?_⟩
  · rw [Matrix.mul_assoc _ P S,hk,hs,← Matrix.mul_assoc B,← hv]
  rw [Matrix.mul_assoc _ P S,hl,hx]

omit [DecidableEq I] in
theorem zero_test (hv : P*V*P = B*P) (hz : B*(P*S) = 0) (W : Mat I) :
    Test P W S V 0 0 := by
  constructor
  · rw [Matrix.mul_zero]
  · rw [hv,Matrix.mul_assoc B,hz,Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_mul]
  rw [Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_mul,zero_smul]

omit [DecidableEq I] in
theorem adjoint_cut (hp : Cut P) (hv : P*V*P = B*P) (hc : Commute P B) :
    P*Vᴴ*P = Bᴴ*P := by
  rw [← hc.eq] at hv
  simpa only [conjTranspose_mul,hp.adj.eq,Matrix.mul_assoc] using congrArg Matrix.conjTranspose hv

omit [DecidableEq I] in
theorem adjoint_comm (hp : Cut P) (hc : Commute P B) : Commute P Bᴴ := by
  simpa only [Commute,SemiconjBy,conjTranspose_mul,hp.adj.eq] using congrArg Matrix.conjTranspose hc.eq.symm

end Fermi

end Exciton
