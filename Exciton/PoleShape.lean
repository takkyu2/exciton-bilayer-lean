module

public import Exciton.PoleLace
public import Exciton.PoleWeighted

/-! The first derivative on the free two-island ground space is the sum of both local squares. -/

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

variable {A₁ A₂ P₁ : Mat (Fock X)} {B₁ B₂ P₂ : Mat (Fock Y)}
    {δ ρ : ℝ}


theorem single_form (hs : Alternating g L) :
    both g * relative g 0 * both g = ((1/2:ℝ) • form g) * both g := by
  rw [relative,zero_smul,sub_zero,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,(both_cut g).square,compressed_onsite hs,Matrix.add_mul,Matrix.smul_mul,
    Matrix.one_mul,add_sub_cancel_left]

theorem first_diff (g : Net X E) (Y : Type) [DecidableEq Y] (x : X) :
    diff (firstOcc g Y x) = lace (deviation g x) 1 := by
  have hi : (1 : Mat (Finset X × Finset Y)) =
      (1:Mat (Finset X)) ⊗ₖ (1:Mat (Finset Y)) := one_kronecker_one.symm
  rw [firstOcc,diff,hi,lace_channel,lace_channel,channel_one,← lace_sub_l]
  rfl

theorem last_diff (X : Type) [DecidableEq X] (f : Net Y R) (y : Y) :
    diff (lastOcc X f y) = lace 1 (deviation f y) := by
  have hi : (1 : Mat (Finset X × Finset Y)) =
      (1:Mat (Finset X)) ⊗ₖ (1:Mat (Finset Y)) := one_kronecker_one.symm
  rw [lastOcc,diff,hi,lace_channel,lace_channel,channel_one,← lace_sub_r]
  rfl

def squareLaw (g : Net X E) (f : Net Y R) :=
  (1/2:ℝ) • ((∑ x, diff (firstOcc g Y x) * diff (firstOcc g Y x)) +
    ∑ y, diff (lastOcc X f y) * diff (lastOcc X f y))

theorem square_eq (g : Net X E) (f : Net Y R) :
    squareLaw g f = joined ((1/2:ℝ) • form g) ((1/2:ℝ) • form f) := by
  have he (T : X → Mat (Fock X)) :
      lace (∑ x, T x) (1:Mat (Fock Y)) = ∑ x, lace (T x) 1 := by
    ext i j
    simp only [lace,submatrix_apply,kroneckerMap_apply,Matrix.sum_apply,Finset.sum_mul]
  have hi (T : Y → Mat (Fock Y)) :
      lace (1:Mat (Fock X)) (∑ y, T y) = ∑ y, lace 1 (T y) := by
    ext i j
    simp only [lace,submatrix_apply,kroneckerMap_apply,Matrix.sum_apply,Finset.mul_sum]
  simp only [form,squareLaw,joined,lace_real_l,lace_real_r,he,hi,first_diff,last_diff,
    lace_mul,Matrix.one_mul,smul_add]

end Fermi

end Exciton
