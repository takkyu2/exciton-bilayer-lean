module

public import Exciton.Helix

/-! Embed the U(1) action by actual changes of particle number on each physical matrix unit. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Helix
open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate Kronecker
open Coupled

variable {T Z R ι : Type} [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z]
    [Fintype R] [Fintype ι] [DecidableEq ι] {U : ℝ}
variable (D : Layout T Z U) (z : ℂ)

open Layout

def tally (v : Fock Z) := v.1.card

theorem unit_degree (a : T) (i j : D.Spin a) (v w : Fock Z) (hv : D.unit a i j v w ≠ 0) :
    (i.val:ℤ)-j.val = (tally v:ℤ)-tally w := by
  have ht := congrArg (fun M => M v w) (D.move_species a i j false)
  simp only [species_diag,Matrix.add_apply,diagonal_mul,mul_diagonal,Matrix.smul_apply,
    smul_eq_mul,mul_comm (D.unit a i j v w),← add_mul] at ht
  have hh : tally v + j.val = tally w + i.val := by
    change kind false v + j.val = kind false w + i.val
    exact_mod_cast mul_right_cancel₀ hv ht
  omega

theorem unit_roll (a : T) (i j : D.Spin a) :
    roll tally z (D.unit a i j) = Coupled.phase z (j.val-i.val:ℤ) • D.unit a i j := by
  simpa only [neg_sub] using Helix.pure z (unit_degree D a i j)

theorem join (a c : T) {X : Type} (e : D.Spin a × D.Spin c ≃ X) (b : X → ℕ)
    (he : ∀ i j, (b (e j):ℤ)-b (e i) =
      (j.1.val-i.1.val:ℤ) + (j.2.val-i.2.val:ℤ)) (M : Mat X) :
    roll tally z (D.insertPair a c e M) = D.insertPair a c e (roll b z M) := by
  change roll tally z (D.joinOp a c (M.submatrix e e)) =
    D.joinOp a c ((roll b z M).submatrix e e)
  simp only [joinOp,map_sum,map_smul,Matrix.submatrix_apply,product,unit_roll,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,composition,roll_apply,he,mul_comm (M _ _),add_comm]

end Helix

end Exciton
