module

public import Exciton.CoupledTwist
public import Exciton.CoupledLetter

/-! Insert a face matrix on the selected trees with exact spectator deltas on the opposite trees. -/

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

variable {v : Bool} {x y : Pair n} {a l : Bool}

def takeArm (a : Bool) (x : Pair n) := if a then x.2 else x.1

def attach (a : Bool) (M : Mat (At n)) : Mat (Pair n) :=
  if a then (1 : Mat (At n)) ⊗ₖ M else M ⊗ₖ (1 : Mat (At n))

theorem attach_apply (a : Bool) (M : Mat (At n)) (x y : Pair n) :
    attach a M x y = if takeArm (!a) x = takeArm (!a) y then
      M (takeArm a x) (takeArm a y) else 0 := by
  cases a <;> simp [attach,takeArm,kroneckerMap_apply,Matrix.one_apply]

def between (n : ℕ) (a l : Bool) : Mat (Pair n) →ₗ[ℂ] Mat (Pair n × Pair n) where
  toFun M := Matrix.of fun x y =>
    if takeArm (!a) x.1 = takeArm (!a) y.1 ∧ takeArm (!l) x.2 = takeArm (!l) y.2 then
      M (takeArm a x.1,takeArm l x.2) (takeArm a y.1,takeArm l y.2) else 0
  map_add' M L := by
    ext
    simp only [Matrix.of_apply,Matrix.add_apply]
    split <;> simp
  map_smul' z M := by
    ext
    simp only [Matrix.of_apply,Matrix.smul_apply,RingHom.id_apply]
    split <;> simp

theorem between_apply (a l : Bool) (M : Mat (Pair n)) (x y : Pair n × Pair n) :
    between n a l M x y =
    if takeArm (!a) x.1 = takeArm (!a) y.1 ∧ takeArm (!l) x.2 = takeArm (!l) y.2 then
      M (takeArm a x.1,takeArm l x.2) (takeArm a y.1,takeArm l y.2) else 0 := rfl

theorem between_tensor (a l : Bool) (M L : Mat (At n)) :
    between n a l (M ⊗ₖ L) = attach a M ⊗ₖ attach l L := by
  ext x y
  rw [between_apply,kroneckerMap_apply,kroneckerMap_apply,attach_apply,attach_apply]
  split_ifs <;> simp_all

theorem attach_one (a : Bool) : attach a (1 : Mat (At n)) = 1 := by
  cases a <;> simp [attach]

theorem between_one (n : ℕ) (a l : Bool) : between n a l 1 = 1 := by
  simpa [attach_one] using between_tensor a l (1 : Mat (At n)) 1

theorem attach_zed (n : ℕ) (a : Bool) : attach a (zed n) = axis n (!a) := by cases a <;> rfl
theorem attach_raise (n : ℕ) (a : Bool) : attach a (raise n) = ladder n (!a) true := by cases a <;> rfl
theorem attach_lower (n : ℕ) (a : Bool) : attach a (raise n)ᴴ = ladder n (!a) false := by
  cases a <;> simp [ladder,attach,leftUp,rightUp,conjTranspose_kronecker]

end Coupled

end Exciton
