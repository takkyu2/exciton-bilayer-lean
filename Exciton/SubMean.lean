module

public import Exciton.ExchangePatch

/-! Restricting a positive observable to a commuting sector only reduces its unnormalised expectation. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Thermal

open Embed Weak Virtual Circuit Cold Defect
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I]
    {A B C P Q S M N : Mat I} {a b c d t : ℝ}

theorem mean_eq (hp : Cut P) (hc : Commute A P) (M : Mat I) :
    mean A P M = (exp A * P * M).trace.re := by
  change (exp A * (P*M*P)).trace.re = _
  rw [← Matrix.mul_assoc,trace_mul_comm _ P,← Matrix.mul_assoc,hc.exp_left.symm.eq,
    Matrix.mul_assoc,(show P*(P*M) = P*M by rw [← Matrix.mul_assoc,hp.square]),
    Matrix.mul_assoc]

theorem restrict_mean (ha : A.IsHermitian) (hp : Cut P) (hq : Cut Q)
    (hc : Commute A P) (hd : Commute A Q) (he : Commute P Q) (hn : 0 ≤ N) :
    mean A (P*Q) N ≤ mean A P N := by
  have hf := hp.joint hq.flip ((Commute.one_right _).sub_right he)
  have ht := mean_ge ha hf hn
  rw [mean_eq hf (hc.mul_right ((Commute.one_right _).sub_right hd)),Matrix.mul_sub,
    Matrix.mul_one,Matrix.mul_sub,Matrix.sub_mul,trace_sub,Complex.sub_re,sub_nonneg] at ht
  rw [mean_eq (hp.joint hq he) (hc.mul_right hd),mean_eq hp hc]
  exact ht

omit [DecidableEq I] in
theorem move_sector (he : Q*(M*P) = M*P)
    {R : Mat I} (hr : Cut R) (hc : Commute M R) (hd : Commute R P) :
    Q*R*(M*(P*R)) = M*(P*R) := by
  rw [← Matrix.mul_assoc M,Matrix.mul_assoc Q R,
    ← Matrix.mul_assoc R,hc.mul_left hd.symm |>.symm.eq,Matrix.mul_assoc (M*P),
    hr.square,← Matrix.mul_assoc,he]

end Thermal

end Exciton
