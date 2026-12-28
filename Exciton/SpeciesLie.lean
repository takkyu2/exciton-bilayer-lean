module

public import Exciton.AdmissibleRows
public import Exciton.Orbitals

/-! Local species symmetry of the centered interaction in the physical canonical representation. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Rotation

open Embed Weak Virtual Magnet Cold Orbital Circuit
open scoped ComplexOrder ComplexConjugate Kronecker MatrixOrder

variable {Z T ι R : Type} [Fintype Z] [DecidableEq Z] [Fintype T] [DecidableEq T]
    [Fintype ι] [DecidableEq ι] [Fintype R] {G : Links T ι} {α : R → ι}
    {g : Net Z R} {x y u v : Z} {i : ι} {a c : T} {U : ℝ}

def psi (x y : Mode Z) := modelField x true * modelField y false

theorem psi_adj (x y : Mode Z) : (psi x y)ᴴ = psi y x := by
  rw [psi,conjTranspose_mul,(model_car Z).adj,(model_car Z).adj]
  rfl

theorem psi_action (x y z : Mode Z) (p : Bool) :
    bracket (psi x y) (modelField z p) =
      (if y = z ∧ p = true then modelField x true else 0) -
      (if x = z ∧ p = false then modelField y false else 0) := by
  have e (A B C : Mat (Fock Z)) :
      bracket (A*B) C = A*(B*C+C*B)-(A*C+C*A)*B := by
    change A*B*C-C*(A*B) = _
    noncomm_ring
  rw [psi,e,(model_car Z).anti,(model_car Z).anti]
  cases p <;> simp [mul_ite,ite_mul]

theorem psi_lie (x y u v : Mode Z) :
    bracket (psi x y) (psi u v) =
      (if y = u then psi x v else 0) - (if x = v then psi u y else 0) := by
  change bracket (psi x y) (modelField u true * modelField v false) = _
  rw [bracket_mul,psi_action,psi_action]
  simp [psi,ite_mul,mul_ite,sub_eq_add_neg]

theorem psi_same (x y : Z) (b : Bool) :
    psi (x,b) (y,b) = species (singleHop x y) b := by
  cases b
  · change (bit x true ⊗ₖ 1) * (bit y false ⊗ₖ 1) = singleHop x y ⊗ₖ bar 1
    rw [bar_one,← mul_kronecker_mul,Matrix.one_mul]; rfl
  change (parity Z ⊗ₖ bit x true) * (parity Z ⊗ₖ bit y false) = 1 ⊗ₖ bar (singleHop x y)
  rw [bar_hop,← mul_kronecker_mul,parity_sq]; rfl

def upAt (x : Z) := psi (x,false) (x,true)
def chargeAt (x : Z) := psi (x,false) (x,false) - psi (x,true) (x,true)

theorem spin_lie (x y : Z) :
    bracket (upAt x) (upAt y)ᴴ = if x = y then chargeAt x else 0 := by
  unfold upAt
  rw [psi_adj,psi_lie]
  by_cases he : x = y <;> simp [*,chargeAt]

theorem spin_high (x y : Z) :
    bracket (upAt x) (chargeAt y) = if x = y then -((2:ℂ) • upAt x) else 0 := by
  rw [upAt,chargeAt,map_sub,psi_lie,psi_lie]
  by_cases he : x = y <;> simp [*,two_smul]
  abel

end Rotation

end Exciton
