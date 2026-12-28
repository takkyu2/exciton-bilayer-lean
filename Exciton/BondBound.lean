module

public import Exciton.LocalComm

/-! Uniform Hilbert space norm bound for a physical hopping term, including both species. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y Z E R : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype E] [Fintype R]
    {p : X → Z} {q : Y → Z} {x x' : X} {y y' : Y} {z z' : Z}
    {g : Net X E} {f : Net Y R} {m n : ℕ} {U γ : ℝ}
    {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}
variable {e : X ⊕ Y ≃ Z} {M : Change X Y Z}

variable {S T A B : Mat (Finset Z)} {D : Z → Prop} {W : Mat (Fock Z)}

theorem contract {I : Type} [Fintype I] [DecidableEq I] {K : Mat I} (h : K*Kᴴ*K = K) : ‖K‖ ≤ 1 := by
  have ht : ‖Kᴴ*K‖ * ‖Kᴴ*K‖ = ‖Kᴴ*K‖ := by
    rw [← CStarRing.norm_star_mul_self,star_eq_conjTranspose,conjTranspose_mul,
      conjTranspose_conjTranspose,Matrix.mul_assoc Kᴴ,← Matrix.mul_assoc K,h]
  have hk : ‖Kᴴ*K‖ ≤ 1 := by nlinarith
  rw [← star_eq_conjTranspose,CStarRing.norm_star_mul_self] at hk
  nlinarith

theorem bit_partial (z : Z) (b : Bool) : bit z b * (bit z b)ᴴ * bit z b = bit z b := by
  have hh := congrArg (fun A => A * bit z b) (bit_unit z b)
  rw [bit_adj]
  simpa only [Matrix.add_mul,Matrix.mul_assoc (bit z (!b)),bit_square,Matrix.mul_zero,
    add_zero,Matrix.one_mul] using hh

theorem bit_channels (z : Z) (b : Bool) :
    ‖channel (bit z b) (1:Mat (Finset Z))‖ ≤ 1 ∧
    ‖channel (1:Mat (Finset Z)) (bit z b)‖ ≤ 1 := by
  constructor <;> apply contract <;>
    rw [channel_adjoint,channel_mul,channel_mul,bit_partial,conjTranspose_one,
      Matrix.one_mul,Matrix.one_mul]

theorem bond_bound (z z' : Z) : ‖bondOp z z'‖ ≤ 2 := by
  have ht : (1:Mat (Finset Z)) = 1*1 := (Matrix.one_mul _).symm
  have hl : ‖channel (singleHop z z') (1:Mat (Finset Z))‖ ≤ 1 := by
    rw [singleHop,ht,← channel_mul]
    exact (norm_mul_le ..).trans ((mul_le_mul (bit_channels _ _).1 (bit_channels _ _).1 (norm_nonneg _) zero_le_one).trans (by simp))
  have hr : ‖channel (1:Mat (Finset Z)) (singleHop z z')‖ ≤ 1 := by
    rw [singleHop,ht,← channel_mul]
    exact (norm_mul_le ..).trans ((mul_le_mul (bit_channels _ _).2 (bit_channels _ _).2 (norm_nonneg _) zero_le_one).trans (by simp))
  exact (norm_add_le ..).trans ((add_le_add hl hr).trans (by norm_num))


end Embed

end Exciton
