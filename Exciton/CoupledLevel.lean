module

public import Exciton.CoupledSquare

/-! The conserved square and the longitudinal sectors. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Coupled

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {n k m : ℕ} {t s b c u : ℝ} {z w : ℂ}

theorem step_comm (n : ℕ) : Commute (cas n) (stepUp n) := by
  show cas n * stepUp n = stepUp n * cas n
  conv_lhs => rw [cas_back]
  conv_rhs => rw [cas]
  simp only [Matrix.sub_mul,Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc,step_grade]
  rw [← Matrix.mul_assoc (mag n) (stepUp n),step_grade,Matrix.add_mul,Matrix.mul_assoc]
  abel

theorem step_adj (n : ℕ) :
    mag n * (stepUp n)ᴴ = (stepUp n)ᴴ * mag n - (stepUp n)ᴴ := by
  have he := congrArg Matrix.conjTranspose (step_grade n)
  rw [conjTranspose_mul,conjTranspose_add,conjTranspose_mul,(mag_adj n).eq] at he
  exact eq_sub_of_add_eq he.symm

theorem mag_comm (n : ℕ) : Commute (cas n) (mag n) := by
  show cas n * mag n = mag n * cas n
  have h : mag n * ((stepUp n)ᴴ * stepUp n) = (stepUp n)ᴴ * stepUp n * mag n := by
    rw [← Matrix.mul_assoc,step_adj,Matrix.sub_mul,Matrix.mul_assoc,step_grade,Matrix.mul_add,
      add_sub_cancel_right,Matrix.mul_assoc]
  rw [cas,Matrix.mul_add,Matrix.mul_add,h,← Matrix.mul_assoc _ (mag n) (mag n),
    Matrix.add_mul,Matrix.add_mul]

theorem mag_entry (i j : Pair n) : mag n i j =
    if i=j then (((i.1.val+i.2.val:ℕ):ℂ)-n) else 0 := by
  rcases i with ⟨i,k⟩
  rcases j with ⟨j,l⟩
  by_cases hi : i = j <;> by_cases hk : k = l <;>
    simp [mag,leftZ,rightZ,zed,coord,kroneckerMap_apply,hi,hk]
  ring

def level (i : Pair n) := i.1.val + i.2.val
def mask (n k : ℕ) : Mat (Pair n) := diagonal fun i => if level i = k then 1 else 0

theorem mag_mask (n k : ℕ) : mag n * mask n k = ((k:ℂ)-n) • mask n k := by
  ext i j
  by_cases h : i = j
  · subst j
    by_cases he : level i = k
    · simp [mask,mag_entry,← he,level]
    simp [mask,mag_entry,he]
  simp [mask,mag_entry,h]

theorem mask_mag (n k : ℕ) : mask n k * mag n = ((k:ℂ)-n) • mask n k := by
  have ha : (mask n k).IsHermitian := by
    ext i j
    by_cases he : i = j
    · subst j; simp [mask]
    simp [mask,he,Ne.symm he]
  simpa only [conjTranspose_mul,ha.eq,(mag_adj n).eq,conjTranspose_smul,star_sub,star_natCast] using
    congrArg Matrix.conjTranspose (mag_mask n k)

end Coupled

end Exciton
