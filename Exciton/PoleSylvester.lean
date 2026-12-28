module

public import Exciton.PoleMetric

/-! Regularize the projected Sylvester equation by the identity on the orthogonal complement. -/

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

variable {B₀ C₀ : Matrix X Y ℂ} {r s : ℝ}


def projectContact (g : Net X E) (f : Net Y R) : Matrix X Y ℂ →ₗ[ℝ] Matrix X Y ℂ where
  toFun := restricted g f
  map_add' _ _ := by rw [restricted,Matrix.mul_add,Matrix.add_mul]; rfl
  map_smul' _ _ := by rw [restricted,Matrix.mul_smul,Matrix.smul_mul]; rfl

def averaged (g : Net X E) (f : Net Y R) : Matrix X Y ℂ →ₗ[ℝ] Matrix X Y ℂ where
  toFun := transport g f
  map_add' A B := by
    simp only [transport,Matrix.mul_add,Matrix.add_mul,smul_add]
    abel
  map_smul' a A := by
    change transport g f (a • A) = a • transport g f A
    rw [transport,Matrix.mul_smul,Matrix.smul_mul,← smul_add,smul_comm,transport]

def sylvester (g : Net X E) (f : Net Y R) :=
  let P := projectContact g f
  P.comp ((averaged g f).comp P) + (LinearMap.id - P)

theorem sylvester_apply (g : Net X E) (f : Net Y R) (C : Matrix X Y ℂ) :
    sylvester g f C = restricted g f (transport g f (restricted g f C)) +
      (C - restricted g f C) := rfl

theorem sylvester_on (g : Net X E) (f : Net Y R) (C : Matrix X Y ℂ) :
    restricted g f (sylvester g f C) = restricted g f (transport g f (restricted g f C)) := by
  have he : restricted g f = projectContact g f := rfl
  rw [sylvester_apply,he,map_add,map_sub,← he,restrict_twice,restrict_twice,sub_self,add_zero]

theorem sylvester_range (hh : sylvester g f B' = restricted g f C) :
    restricted g f B' = B' ∧ restricted g f (transport g f B') = restricted g f C := by
  have he := sylvester_on g f B'
  rw [hh,restrict_twice] at he
  rw [sylvester_apply,← he,add_eq_left,sub_eq_zero] at hh
  rw [← hh] at he
  exact ⟨hh.symm,he.symm⟩

end Fermi

end Exciton
