module

public import Exciton.SectionSum

/-! An auxiliary field vanishing on the target sector is invisible to the canonical insertion. -/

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
variable {f : ℝ → ℝ → ℝ} {ν μ : ℝ}

variable {X R : Mat (Fock Z)}

theorem section_bound (hr : Exciton.Bound R a) (m k : ℕ) :
    Exciton.Bound (sectionAt Z m k * R) a := by
  have h (i j : Fock Z) : ‖(sectionAt Z m k * R) i j‖ ≤ ‖R i j‖ := by
    rw [sectionAt,diagonal_mul]
    split <;> simp
  exact ⟨fun i => (sum_le_sum fun j _ => h i j).trans (hr.1 i),
    fun j => (sum_le_sum fun i _ => h i j).trans (hr.2 j)⟩

theorem source_insertion (hx : Commute X (sectionAt Z m k))
    (hf : f m k = 0) (hr : Exciton.Bound R a) (ha : 0 ≤ a) :
    ‖(exp X * sectionAt Z m k * R).trace‖ ≤ a * (exp (symmPart (X + source Z f))).trace.re := by
  have hz := source_level (Z:=Z) m k f
  rw [Through,hf,zero_smul,Matrix.mul_zero] at hz
  have ht : Through (sectionAt Z m k) (X + source Z f) X := by
    rw [Through,Matrix.add_mul,hz,add_zero,hx.eq]
  have hs := ht.exp
  rw [Through,← (show Through (sectionAt Z m k) X X from hx.eq).exp] at hs
  rw [← hs,Matrix.mul_assoc]
  exact insertion (section_bound hr _ _) ha _


end Thermal

end Exciton
