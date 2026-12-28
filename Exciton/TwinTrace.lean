module

public import Exciton.TurnEigen
public import Exciton.FocalGuard

/-! A two-generator trace inequality at a short rational time, with arbitrary complex insertions. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Ribbon

open Embed Cold Virtual Magnet Circuit Thermal Cascade
open scoped ComplexOrder MatrixOrder ComplexConjugate
open Filter Topology
variable {I : Type} [Fintype I] [DecidableEq I]
    {A B C H S : Mat I} {k n m : ℕ} {b c u v τ : ℝ}
variable {D X Y P R : Mat I} {t r a : ℝ}


theorem single_shade [Nonempty I] (he : n = k+k) (hk : 0 < k)
    (ha : (exp (symmPart A)).trace.re ≤ b) :
    shade k (exp (dt n • A)) ≤ b := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hh := push_shade (H:=0) (A:=dt n • A) (b:=b) hk
  simp only [exp_zero,one_mul] at hh
  apply hh
  intro s _
  simpa only [pushed,smul_zero,neg_zero,exp_zero,one_mul,mul_one,add_zero,
      symm_real,smul_smul,← he,dt,mul_inv_cancel₀ hn,one_smul] using ha

theorem pair_trace [Nonempty I] (he : n = k+k) (hk : 0 < k)
    (ha : (exp (symmPart A)).trace.re ≤ b) (hb : (exp (symmPart B)).trace.re ≤ b)
    (hc : ‖C‖ ≤ 1) (hd : ‖D‖ ≤ 1) :
    ‖(exp ((1-dt n) • A) * C * exp (dt n • B) * D).trace‖ ≤ b := by
  cases n with
  | zero => omega
  | succ n =>
    let x := exp (dt (n+1) • A)
    let y := exp (dt (n+1) • B) * D
    let V : Fin (n+1) → Mat I := Fin.cons y (fun _ => x)
    have hh (j) : shade k (V j) ≤ b := by
      cases j using Fin.cases with
      | zero =>
        simp only [V,Fin.cons_zero]
        exact (shade_right k hd _).trans (single_shade he hk hb)
      | succ j => simp only [V,Fin.cons_succ]; exact single_shade he hk ha
    have hx := test_abs he hk hh hc
    have hw : Cascade.row V = y * x^n := by
      rw [Cascade.row,show V 0 = y from rfl,← Cascade.row_const]
      rfl
    have ht : (n:ℝ) * dt (n+1) = 1 - dt (n+1) := by
      rw [dt,Nat.cast_add,Nat.cast_one]; field_simp; ring
    rw [hw,show x^n = exp ((1-dt (n+1)) • A) by
      unfold x; rw [← Matrix.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,ht],
      ← Matrix.mul_assoc,trace_mul_comm] at hx
    simpa only [y,Matrix.mul_assoc] using hx

end Ribbon

end Exciton
