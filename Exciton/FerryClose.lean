module

public import Exciton.FerryFlow

/-! Closing an ordered path in the trace while keeping the projection at its physical location. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Kraus

open scoped ComplexOrder ComplexConjugate
variable {I : Type} [Fintype I] {A B C D E F R S : Mat I} {p q : ℂ}

theorem close_pair (hab : Commute A B) (br : Commute B E) (er : Commute D E)
    (h₁ : A*C*E = p • E) (h₂ : B*D*F = q • F) :
    A*B*(C*D)*(E*F) = (p*q) • (E*F) := by
  rw [hab.eq,Matrix.mul_assoc B A,← Matrix.mul_assoc A C,Matrix.mul_assoc B,Matrix.mul_assoc (A*C),
    ← Matrix.mul_assoc D,er.eq,Matrix.mul_assoc E D,← Matrix.mul_assoc (A*C) E,h₁,Matrix.smul_mul,Matrix.mul_smul,
    ← Matrix.mul_assoc B,br.eq,Matrix.mul_assoc E B,← Matrix.mul_assoc B D,h₂,Matrix.mul_smul,
    smul_smul]

theorem close_spectator (hr : Commute R B) (hs : Commute R C) (hi : R*R=R)
    (he : A*B*C = p • C) :
    A*R*B*(C*R) = p • (C*R) := by
  rw [Matrix.mul_assoc A R,hr.eq,← Matrix.mul_assoc A B,Matrix.mul_assoc (A*B),
    ← Matrix.mul_assoc R C,hs.eq,Matrix.mul_assoc C R,hi,← Matrix.mul_assoc,he,Matrix.smul_mul]

theorem cyclic_close (ha : Commute R E) (hs : Commute S E) (hp : Commute S A) (he : E*A = A)
    (hm : A*B*E = p • E) :
    (R*A*(S*B)).trace = p * (R*(S*E)).trace := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc A,hp.symm.eq,Matrix.mul_assoc S,
    ← Matrix.mul_assoc R S]
  have ht : Commute (R*S) E := by
    exact ha.mul_left hs
  rw [← he,Matrix.mul_assoc E,← Matrix.mul_assoc (R*S),ht.eq,Matrix.mul_assoc E,
    trace_mul_comm E,Matrix.mul_assoc,hm,Matrix.mul_smul,trace_smul,smul_eq_mul,
    Matrix.mul_assoc]

end Kraus

end Exciton
