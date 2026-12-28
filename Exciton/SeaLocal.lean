module

public import Exciton.SeaColor

/-! The local zero-mode occupation is a scaled projection, including at dark sites. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Fermi

open Cold Weak Magnet Virtual Circuit Spread
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {X I J E : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype E] {g : Net X E} {L : Finset X}
    {x y z : X} {U t b γ a : ℝ} {A B C P : Mat I} {K M N : Mat (Finset X)} {H : Mat (Fock X)}


def lowMode (g : Net X E) (x : X) := mode x (zeroBand g)
def localOcc (g : Net X E) (x : X) := lowMode g x * (lowMode g x)ᴴ

theorem lowMode_eq (g : Net X E) (x : X) :
    (lowMode g x)ᴴ * lowMode g x + localOcc g x =
      weightAt g x • (1 : Mat (Finset X)) := by
  rw [localOcc,lowMode,mode_car,(zero_cut g).adj.eq,(zero_cut g).square,
    weight_entry,Complex.coe_smul]

theorem lowMode_square (g : Net X E) (x : X) : lowMode g x * lowMode g x = 0 := by
  have ht := mode_odd x x (zeroBand g) (zeroBand g)
  rw [← two_smul ℝ] at ht
  exact (smul_eq_zero.mp ht).resolve_left (by norm_num)

theorem localOcc_square (g : Net X E) (x : X) :
    localOcc g x * localOcc g x = weightAt g x • localOcc g x := by
  have he : localOcc g x * lowMode g x = weightAt g x • lowMode g x := by
    have ht := eq_sub_of_add_eq (lowMode_eq g x)
    rw [localOcc,Matrix.mul_assoc,ht,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
      localOcc,← Matrix.mul_assoc,lowMode_square,Matrix.zero_mul,sub_zero]
  calc
    _ = localOcc g x * (lowMode g x * (lowMode g x)ᴴ) := rfl
    _ = _ := by rw [← Matrix.mul_assoc,he,Matrix.smul_mul,localOcc]

theorem localOcc_ge (g : Net X E) (x : X) : 0 ≤ localOcc g x :=
  (posSemidef_self_mul_conjTranspose _).nonneg

theorem localOcc_le (g : Net X E) (x : X) :
    localOcc g x ≤ weightAt g x • (1 : Mat (Finset X)) := by
  rw [← lowMode_eq]
  exact le_add_of_nonneg_left (posSemidef_conjTranspose_mul_self _).nonneg

end Fermi

end Exciton
