module

public import Exciton.SeaMove
public import Exciton.JointFields

/-! Superpose the creation operators with a column of the one-body spectral projection. -/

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


def mode (x : X) : Mat X →ₗ[ℂ] Mat (Finset X) where
  toFun D := ∑ i, D i x • bit i true
  map_add' D F := by simp [add_smul,sum_add_distrib]
  map_smul' z D := by simp [Finset.smul_sum,mul_smul]

theorem mode_one (x : X) : mode x 1 = bit x true := by
  change (∑ i : X, (1 : Mat X) i x • bit i true) = _
  simp [Matrix.one_apply,ite_smul]

theorem mode_bit (x y : X) (A : Mat X) :
    (mode x A)ᴴ * bit y true + bit y true * (mode x A)ᴴ = star (A y x) • (1:Mat (Finset X)) := by
  change (∑ i, A i x • bit i true)ᴴ * _ + _ * (∑ i, A i x • bit i true)ᴴ = _
  simp only [conjTranspose_sum,conjTranspose_smul,Finset.sum_mul,Finset.mul_sum,
    Matrix.smul_mul,Matrix.mul_smul,← sum_add_distrib,← smul_add]
  simp [bit_ant,smul_ite]

theorem mode_car (x y : X) (A B : Mat X) :
    (mode x A)ᴴ * mode y B + mode y B * (mode x A)ᴴ =
    (Aᴴ * B) x y • (1 : Mat (Finset X)) := by
  change _ * (∑ i, B i y • bit i true) + (∑ i, B i y • bit i true) * _ = _
  simp only [Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    ← sum_add_distrib,← smul_add,mode_bit,smul_smul,Matrix.mul_apply,conjTranspose_apply,
    Finset.sum_smul]
  exact sum_congr rfl fun i _ => by rw [mul_comm]

theorem mode_odd (x y : X) (A B : Mat X) :
    mode x A * mode y B + mode y B * mode x A = 0 := by
  have he (i : X) : bit i true * mode y B + mode y B * bit i true = 0 := by
    change _ * (∑ j, B j y • bit j true) + (∑ j, B j y • bit j true) * _ = _
    simp only [Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
      ← sum_add_distrib,← smul_add,bit_odd,smul_zero,sum_const_zero]
  change (∑ i, A i x • bit i true) * _ + _ * (∑ i, A i x • bit i true) = _
  simp only [Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    ← sum_add_distrib,← smul_add,he,smul_zero,sum_const_zero]

end Fermi

end Exciton
