module

public import Exciton.ChargeCut

/-! Off-diagonal number sectors are dominated by the two balanced sectors in the positive cone. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Thermal

open Embed Weak Virtual Circuit
open scoped ComplexOrder ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B C D P Q S : Mat I} {W : Matrix I J ℂ} {a b c d t : ℝ}

variable {P' B' D' : Mat J} {γ δ : ℝ}
open scoped MatrixOrder
variable {G F H R : Mat I} {x y z : ℝ}
open Cold Defect
variable {M N : Mat I} {c u v : ℝ}
open Magnet
variable {Z : Type} [Fintype Z] [DecidableEq Z] {m k n : ℕ}

open Spread
open scoped Kronecker

def singleSection (Z : Type) [DecidableEq Z] (m : ℕ) : Mat (Finset Z) :=
  diagonal fun i => if i.card = m then 1 else 0

omit [Fintype Z] in
theorem section_cross (m n : ℕ) :
    sectionAt Z m n = cross (singleSection Z m) (singleSection Z n) := by
  ext ⟨i,j⟩ ⟨u,v⟩
  by_cases hi : i=u <;> by_cases hj : j=v <;>
    simp [sectionAt,singleSection,cross,kroneckerMap_apply,counts,hi,hj,ite_and]
  split_ifs <;> rfl

theorem mass_diagonal {M : Mat (Fock Z)} (ha : M.IsHermitian) (hp : Positive (exp M))
    (m n : ℕ) :
    massOf (sectionAt Z m n) M ≤
      (massOf (sectionAt Z m m) M + massOf (sectionAt Z n n) M)/2 := by
  have hr := (Complex.pos_iff.mp (exp_positive ha).trace_pos).1
  let R := exp M
  let X := singleSection Z m
  let Y := singleSection Z n
  have he := hp.symmetry X Y
  have hh := hp.score_nonneg hr ((-1:ℝ) • X + Y)
  rw [mixed_lin,he] at hh
  have ht : mixed R X Y ≤ (mixed R X X + mixed R Y Y) / 2 := by
    unfold X Y R
    unfold score at hh
    linarith
  simp only [Spread.mixed,R,X,Y,← section_cross] at ht
  rw [massOf,massOf,massOf]
  field_simp at ht
  linarith

end Thermal

end Exciton
