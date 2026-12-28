module

public import Exciton.SpinBalance

/-! The exact charge shifts of one- and two-step matrix elements. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y E R : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype E] [Fintype R] {g : Net X E} {f : Net Y R}
    {m n : ℕ} {U : ℝ} {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}

def Graded (A : Mat (Both X Y)) (r : ℤ) :=
  ∀ u v : ℝ, bracket (balance X Y u v) A = (r * (u-v)) • A

variable {A B : Mat (Both X Y)} {r s : ℤ}

theorem Graded.add (ha : Graded A r) (hb : Graded B r) : Graded (A + B) r := by
  intro u v; rw [map_add,ha,hb,smul_add]

theorem Graded.neg (ha : Graded A r) : Graded (-A) r := by
  intro u v; rw [map_neg,ha,smul_neg]

theorem Graded.mul (ha : Graded A r) (hb : Graded B s) : Graded (A * B) (r+s) := by
  intro u v
  rw [bracket_mul,ha,hb,Matrix.smul_mul,Matrix.mul_smul,← add_smul,Int.cast_add,add_mul]

theorem Graded.adj (ha : Graded A r) : Graded Aᴴ (-r) := by
  intro u v
  have ht := congrArg Matrix.conjTranspose (ha u v)
  rw [bracket_adjoint,(balance_hermitian ..).eq,conjTranspose_smul,star_trivial] at ht
  rw [opposite,ht,Int.cast_neg,neg_mul,neg_smul]

theorem grade_green (g : Net X E) (f : Net Y R) (U : ℝ) :
    Graded (green (unionH_hermitian g f U)) 0 := by
  intro u v; rw [balance_green,Int.cast_zero,zero_mul,zero_smul]

theorem grade_hop (C : Matrix X Y ℂ) : Graded (liftField (bridge C)) 1 := by
  intro u v; rw [balance_hop,Int.cast_one,one_mul]

theorem grade_orient (g : Net X E) (f : Net Y R) (U : ℝ) (C : Matrix X Y ℂ) :
    Graded (orientation g f U C) 2 :=
  (((grade_hop C).mul (grade_green g f U)).mul (grade_hop C)).neg

theorem grade_return (g : Net X E) (f : Net Y R) (U : ℝ) (C : Matrix X Y ℂ) :
    Graded (returns g f U C) 0 := by
  have ha := grade_hop C
  have hb := grade_green g f U
  exact ((((ha.mul hb).mul ha.adj).add ((ha.adj.mul hb).mul ha))).neg


end Virtual

end Exciton
