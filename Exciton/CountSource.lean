module

public import Exciton.TwoCounts

/-! Functions of both conserved particle numbers and the trace on one sector. -/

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

def source (Z : Type) [DecidableEq Z] (f : ℝ → ℝ → ℝ) :=
  levels (fun i : Fock Z => f i.1.card i.2.card)

def taxBoth (m : ℕ) (ν μ : ℝ) (x y : ℝ) := μ*(x-y) - ν*(|x-m|+|y-m|)

def BoundedShift (f : ℝ → ℝ → ℝ) (a : ℝ) :=
  ∀ x y z w, |f x y - f z w| ≤ a * (|x-z|+|y-w|)

theorem taxBoth_shift (m : ℕ) (hν : 0 ≤ ν) (μ : ℝ) :
    BoundedShift (taxBoth m ν μ) (ν+|μ|) := by
  intro x y z w
  have hh (x y : ℝ) : |(|x-m| - |y-m|)| ≤ |x-y| := by
    simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (x-m) (y-m)
  rw [taxBoth,taxBoth,sub_sub_sub_comm,← mul_sub,← mul_sub,sub_sub_sub_comm x y,
    add_sub_add_comm]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hν,add_mul,add_comm (ν * _)]
  exact add_le_add (mul_le_mul_of_nonneg_left (abs_sub ..) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (add_le_add (hh x z) (hh y w))) hν)

theorem source_adj (Z : Type) [DecidableEq Z] (f : ℝ → ℝ → ℝ) :
    (source Z f).IsHermitian := levels_adj _

theorem source_level (m n : ℕ) (f : ℝ → ℝ → ℝ) :
    Through (sectionAt Z m n) (source Z f) (f m n • (1:Mat (Fock Z))) := by
  rw [Through,Matrix.mul_smul,Matrix.mul_one]
  ext i j
  rw [source,levels,diagonal_mul,Matrix.smul_apply,Complex.real_smul]
  by_cases hi : counts i = (m,n)
  · obtain ⟨ha,hb⟩ := Prod.mk.inj hi
    rw [ha,hb]
  simp [sectionAt,diagonal_apply,hi]

theorem source_mass {M : Mat (Fock Z)} (hc : Commute M (source Z f)) (m n : ℕ) :
    massOf (sectionAt Z m n) (M + source Z f) =
      Real.exp (f m n) * massOf (sectionAt Z m n) M := by
  have he := (source_level (Z:=Z) m n f).exp
  rw [exp_real_one,Through,Matrix.mul_smul,Matrix.mul_one] at he
  rw [massOf,massOf,Matrix.exp_add_of_commute _ _ hc,Matrix.mul_assoc,he,
    Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul]

end Thermal

end Exciton
