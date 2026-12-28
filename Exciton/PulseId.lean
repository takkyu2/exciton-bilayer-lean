module

public import Exciton.CoupledExternal
public import Exciton.CoupledLetter

/-! A bounded resolution of the identity whose classical symbol is exactly the same scalar. -/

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

open Thermal Defect
variable {v g : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]
  {A B D H P Q V : Mat I} {r a : ℝ}

variable {κ ε : ℝ}
open Fermi

variable {J K : Mat (Pair n)} {L : List (Letter × ℝ)}

def red (n : ℕ) (κ : ℝ) := Letter.value n κ (.hop true true)
def blue (n : ℕ) (κ : ℝ) := Letter.value n κ (.hop true false)
def ivory (n : ℕ) (κ : ℝ) := Letter.value n κ (.pole true)

def redWeight (v : ℝ) := (1+1/(2*v))/2
def driftWeight (v κ : ℝ) := -κ/(2*v)
def identityMass (n : ℕ) (κ : ℝ) := κ^2 * n * (n+2) / 4

theorem left_formula (n : ℕ) :
    leftUp n * (leftUp n)ᴴ =
      height n • 1 - leftZ n * leftZ n + leftZ n ∧
    (leftUp n)ᴴ * leftUp n =
      height n • 1 - leftZ n * leftZ n - leftZ n := by
  simp only [leftUp,leftZ,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,
    Matrix.one_mul,raise_lower,lower_raise,add_kronecker,kron_sub_left,smul_kronecker,
    one_kronecker_one,true_and]

theorem resolve (n : ℕ) (κ v : ℝ) :
    (redWeight v:ℂ) • (red n κ * blue n κ) +
    ((1-redWeight v:ℝ):ℂ) • (blue n κ * red n κ) +
    ivory n κ * ivory n κ + (driftWeight v κ:ℂ) • ivory n κ =
      (identityMass n κ:ℂ) • 1 := by
  simp only [red,blue,ivory,Letter.value,ladder,axis,ite_true,Bool.false_eq_true,
    ite_false,← Complex.coe_smul,Matrix.smul_mul,Matrix.mul_smul,(left_formula n).1,
    (left_formula n).2]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,redWeight,
    driftWeight,identityMass,height]
  push_cast
  simp only [div_eq_mul_inv]
  ring

theorem weights_bound (h : Zone n v g κ) (hv : 1 ≤ v) :
    0 ≤ redWeight v ∧ redWeight v ≤ 1 ∧ |driftWeight v κ| ≤ 2 := by
  have hp := h.tilt
  have hk := h.scale
  have hk' : κ ≤ 4 := by nlinarith [h.length,show (0:ℝ) ≤ κ*n by positivity]
  unfold redWeight driftWeight
  rw [abs_div,abs_neg,abs_of_pos hk,abs_of_pos (by positivity : 0 < 2*v)]
  refine ⟨by positivity,?_,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  linarith [show 1/(2*v) ≤ 1 by rw [div_le_iff₀ (by positivity)]; linarith]

theorem symbol_weight (h : Zone n v g κ) :
    1 + (κ*v/2)*(κ*v/2) + driftWeight v κ * (κ*v/2) = identityMass n κ := by
  have hh : driftWeight v κ * (κ*v/2) = -(κ^2)/4 := by
    have hp := h.tilt
    unfold driftWeight
    field_simp
    ring
  rw [hh,identityMass]
  nlinarith [h.transverse]

theorem mass_ge (h : Zone n v g κ) (hv : 1 ≤ v) : 1 ≤ identityMass n κ := by
  unfold identityMass
  nlinarith [mul_nonneg (sq_nonneg κ) (show 0 ≤ v^2-1 by nlinarith),h.transverse]

end Coupled

end Exciton
