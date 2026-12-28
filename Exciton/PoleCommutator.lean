module

public import Exciton.PoleBridge

/-! Double commutators with the local zero-level densities on a one-particle transfer. -/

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

open Thermal
variable {m n k : ℕ} {D : Mat (Fock X)}

variable {Y R : Type} [Fintype Y] [DecidableEq Y] [Fintype R]
    {f : Net Y R} {O' : Finset Y} {C B' : Matrix X Y ℂ} {Q : Mat (Both X Y)}


theorem bracket_def (A B : Mat I) : bracket A B = A*B-B*A := rfl

theorem low_move (g : Net X E) (x u : X) :
    bracket (localOcc g x) (lowMode g u) = zeroBand g x u • lowMode g x := by
  change localOcc g x * lowMode g u - lowMode g u * localOcc g x = _
  rw [localOcc,Matrix.mul_assoc,← Matrix.mul_assoc (lowMode g u),
    eq_neg_of_add_eq_zero_left (low_odd g u x),Matrix.neg_mul,sub_neg_eq_add,
    Matrix.mul_assoc,← Matrix.mul_add,low_car,Matrix.mul_smul,Matrix.mul_one]

theorem occ_adj (g : Net X E) (x : X) : (localOcc g x).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.mp (localOcc_ge g x)).isHermitian

theorem low_remove (g : Net X E) (x u : X) :
    bracket (localOcc g x) (lowMode g u)ᴴ = -(zeroBand g u x) • (lowMode g x)ᴴ := by
  have he := congrArg Matrix.conjTranspose (low_move g x u)
  rw [bracket_adjoint,(occ_adj _ _).eq,Virtual.opposite,conjTranspose_smul] at he
  have hh : star (zeroBand g x u) = zeroBand g u x :=
    congrArg (fun D => D u x) (zero_cut g).adj.eq
  rw [hh] at he
  rw [neg_smul,← he,neg_neg]

def firstOcc (g : Net X E) (Y : Type) [DecidableEq Y] (x : X) :=
  localOcc g x ⊗ₖ (1:Mat (Finset Y))
def lastOcc (X : Type) [DecidableEq X] (f : Net Y R) (y : Y) :=
  (1:Mat (Finset X)) ⊗ₖ localOcc f y

theorem first_move (g : Net X E) (f : Net Y R) (x u : X) (v : Y) :
    bracket (firstOcc g Y x) (narrowBit g f u v) =
    zeroBand g x u • narrowBit g f x v := by
  have he := bracket_mul (localOcc g x) (lowMode g u) (parity X)
  have hh : bracket (localOcc g x) (parity X) = 0 := sub_eq_zero.mpr (local_parity g x).eq
  rw [low_move,hh,Matrix.mul_zero,add_zero,Matrix.smul_mul] at he
  rw [bracket_def] at he
  change firstOcc g Y x * narrowBit g f u v - narrowBit g f u v * firstOcc g Y x = _
  simp only [firstOcc,narrowBit,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
    ← kron_sub_left,he,smul_kronecker]

theorem last_move (g : Net X E) (f : Net Y R) (y : Y) (u : X) (v : Y) :
    bracket (lastOcc X f y) (narrowBit g f u v) =
    -(zeroBand f v y) • narrowBit g f u y := by
  have he := low_remove f y v
  rw [bracket_def] at he
  change lastOcc X f y * narrowBit g f u v - narrowBit g f u v * lastOcc X f y = _
  simp only [lastOcc,narrowBit,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
    ← kron_sub_right,he,kronecker_smul]

end Fermi

end Exciton
