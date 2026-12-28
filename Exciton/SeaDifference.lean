module

public import Exciton.Sea
public import Exciton.JointFields

/-! Two-species density differences, reality and tensor positivity. -/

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


def diff (A : Mat I) := channel A (1:Mat I) - channel (1:Mat I) A

omit [Fintype I] [DecidableEq I] in
theorem channel_ge (ha : 0 ≤ A) (hb : 0 ≤ B) : 0 ≤ channel A B := by
  have h := Matrix.nonneg_iff_posSemidef.mp hb
  have he : bar B = Bᵀ := by
    ext i j
    exact congrArg (fun M => M j i) h.isHermitian.eq
  change 0 ≤ A ⊗ₖ bar B
  rw [he]
  exact ((Matrix.nonneg_iff_posSemidef.mp ha).kronecker h.transpose).nonneg

omit [Fintype I] [DecidableEq I] in
theorem channel_real_l (A B : Mat I) (s : ℝ) : channel (s • A) B = s • channel A B := by
  rw [← Complex.coe_smul,channel_left,Complex.coe_smul]

omit [Fintype I] [DecidableEq I] in
theorem channel_real_r (A B : Mat I) (s : ℝ) : channel A (s • B) = s • channel A B := by
  rw [← Complex.coe_smul,channel_right,Complex.conj_ofReal,Complex.coe_smul]

omit [Fintype I] in
theorem diff_shift (A : Mat I) (r : ℝ) : diff (r • 1 + A) = diff A := by
  rw [diff,channel_add_l,channel_add_r,channel_real_l,channel_real_r,
    add_sub_add_left_eq_sub,diff]

omit [Fintype I] in
theorem diff_adj (h : A.IsHermitian) : (diff A).IsHermitian := by
  rw [IsHermitian,diff,conjTranspose_sub,channel_adjoint,channel_adjoint,h.eq,conjTranspose_one]

theorem diff_square (A : Mat I) :
    diff A * diff A = liftField (A*A) - (2:ℝ) • channel A A := by
  simp only [diff,Matrix.sub_mul,Matrix.mul_sub,channel_mul,Matrix.mul_one,Matrix.one_mul,liftField]
  module

theorem diff_flat (h : A.IsHermitian) (hc : Commute A B) : diff A *ᵥ flat B = 0 := by
  change (cross A 1 - cross 1 A) *ᵥ flat B = _
  rw [sub_mulVec,flat_cross,flat_cross,conjTranspose_one,h.eq,Matrix.mul_one,Matrix.one_mul,
    hc.eq,sub_self]

theorem diff_ge (h : A.IsHermitian) : 0 ≤ diff A * diff A := by
  simpa only [(diff_adj h).eq] using (posSemidef_conjTranspose_mul_self (diff A)).nonneg

end Fermi

end Exciton
