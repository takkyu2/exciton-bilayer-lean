module

public import Exciton.CoupledArms
public import Exciton.CoupledExternal

/-! The three terms of a physical intercell exchange, in the alphabet used for ordered thermal traces. -/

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

abbrev Note := Option Bool

def firstLetter (a : Bool) : Note → Letter
  | .none => .pole (!a)
  | .some i => .hop (!a) i

def lastLetter (l : Bool) : Note → Letter
  | .none => .pole (!l)
  | .some i => .hop (!l) (!i)

def tone (γ : ℝ) (z : ℂ) : Note → ℂ
  | .none => -γ
  | .some true => (γ:ℂ)/2 * z^2
  | .some false => (γ:ℂ)/2 * (z⁻¹)^2

def noteOp (n : ℕ) (a l : Bool) (κ γ : ℝ) (z : ℂ) :=
  ∑ k : Note, tone γ z k • (Letter.value n κ (firstLetter a k) ⊗ₖ Letter.value n κ (lastLetter l k))

theorem between_curved (n : ℕ) (a l : Bool) (z : ℂ) :
    between n a l (curved n z) =
      axis n (!a) ⊗ₖ axis n (!l) + axis n (!a) ⊗ₖ axis n (!l) -
      z^2 • (ladder n (!a) true ⊗ₖ ladder n (!l) false) -
      (z⁻¹)^2 • (ladder n (!a) false ⊗ₖ ladder n (!l) true) := by
  simp only [curved,diagonalPart,hoppingPart,conjTranspose_kronecker,
    conjTranspose_conjTranspose,map_add,map_sub,map_smul,between_tensor,attach_zed,attach_raise,attach_lower]

theorem charge_note (a l : Bool) (k : Note) :
    (firstLetter a k).charge + (lastLetter l k).charge = 0 := by
  rcases k with _|(_|_) <;> simp [firstLetter,lastLetter,Letter.charge,shift]

theorem normalize (n : ℕ) (a l : Bool) (z : ℂ) (b U J : ℝ) {κ : ℝ} (hk : κ ≠ 0) :
    ((-b*U:ℝ):ℂ) • ((J:ℂ) • between n a l (curved n z)) =
      noteOp n a l κ (coupling b U J κ) z := by
  have hk' : (κ:ℂ) ≠ 0 := by exact_mod_cast hk
  rw [between_curved,noteOp,Fintype.sum_option,Fintype.sum_bool]
  simp only [tone,firstLetter,lastLetter,Letter.value,Bool.not_true,Bool.not_false,
    ← Complex.coe_smul,smul_kronecker,kronecker_smul,smul_smul]
  ext i j
  simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul,coupling]
  push_cast
  generalize z⁻¹ = z'
  field_simp
  ring

end Coupled

end Exciton
