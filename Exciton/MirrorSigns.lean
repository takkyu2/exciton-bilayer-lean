module

public import Exciton.Climb

/-! Conjugation by a signed relabeling. The weights on both legs of a tensor have independent signs. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Mirror
open Magnet
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {g : Net X E}
    {m n : ℕ} {x y : X} {L : Finset X}

structure Signs (I J : Type) where
  e : I ≃ J
  s : I → ℂ
  sq : ∀ i, s i * s i = 1

namespace Signs

variable (P : Signs I J)

def act (M : Mat J) : Mat I := Matrix.of fun i j => P.s i * P.s j * M (P.e i) (P.e j)

omit [Fintype I] [Fintype J] in
theorem unit : P.act 1 = 1 := by
  ext i j
  by_cases h : i = j
  · subst j; simp [act,P.sq]
  simp [act,Matrix.one_apply,h]

def change : Mat J →ₐ[ℂ] Mat I where
  toFun := P.act
  map_zero' := by ext; simp [act]
  map_one' := P.unit
  map_add' A B := by ext; simp [act,mul_add]
  map_mul' A B := by
    ext i j
    simp only [act,of_apply,Matrix.mul_apply,Finset.mul_sum]
    rw [← P.e.sum_comp]
    refine sum_congr rfl fun k _ => ?_
    conv => lhs; rw [← one_mul (P.s i * _),← P.sq k]
    ring
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    change P.act (z • 1) = _
    have hs : P.act (z • 1) = z • P.act 1 := by ext; simp [act]; ring
    rw [hs,P.unit]

theorem entry (M : Mat J) (i j : I) :
    P.change M i j = P.s i * P.s j * M (P.e i) (P.e j) := rfl

theorem real_smul (z : ℝ) (M : Mat J) : P.change (z • M) = z • P.change M := by
  simp only [← Complex.coe_smul,map_smul]

theorem exponential (M : Mat J) : P.change (exp M) = exp (P.change M) :=
  map_exp P.change P.change.toLinearMap.continuous_of_finiteDimensional M

theorem trace (M : Mat J) : (P.change M).trace = M.trace := by
  simpa only [Matrix.trace,diag_apply,entry,P.sq,one_mul] using
    (show (∑ i, P.change M i i) = ∑ j, M j j by
      simp only [entry,P.sq,one_mul]
      exact P.e.sum_comp fun j => M j j)

def duplicate : Signs (I × I) (J × J) where
  e := Equiv.prodCongr P.e P.e
  s i := P.s i.1 * P.s i.2
  sq i := by rw [mul_mul_mul_comm,P.sq,P.sq,one_mul]

theorem kron (A B : Mat J) :
    P.duplicate.change (A ⊗ₖ B) = P.change A ⊗ₖ P.change B := by
  ext i j
  simp only [entry,kroneckerMap_apply,duplicate,Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd]
  ring

end Signs

end Mirror

end Exciton
