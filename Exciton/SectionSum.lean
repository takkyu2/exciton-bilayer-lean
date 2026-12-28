module

public import Exciton.CountSource

/-! Sum over both numbers with a volume-independent geometric bound. -/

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

theorem source_comm {M : Mat (Fock Z)} (hc : Conserves counts M) (f : ℝ → ℝ → ℝ) :
    Commute M (source Z f) := by
  show _ * _ = _ * _
  ext i j
  rw [source,levels,diagonal_mul,mul_diagonal,mul_comm]
  by_cases he : M i j = 0
  · simp [he]
  obtain ⟨hl,hr⟩ := Prod.mk.inj (hc i j he)
  rw [hl,hr]

theorem sector_sum (M : Mat (Fock Z)) (m : ℕ) :
    (exp M).trace.re =
    ∑ n ∈ range (m+1+Fintype.card Z), ∑ k ∈ range (m+1+Fintype.card Z),
      massOf (sectionAt Z n k) M := by
  have hs : ∑ n ∈ range (m+1+Fintype.card Z), ∑ k ∈ range (m+1+Fintype.card Z),
      sectionAt Z n k = 1 := by
    ext i j
    have h₁ : i.1.card ∈ range (m+1+Fintype.card Z) :=
      mem_range.mpr (by have := card_le_univ i.1; omega)
    have h₂ : i.2.card ∈ range (m+1+Fintype.card Z) :=
      mem_range.mpr (by have := card_le_univ i.2; omega)
    by_cases he : i = j
    · simp [Matrix.sum_apply,sectionAt,← he,counts,ite_and,Matrix.one_apply,h₁,h₂]
    simp [Matrix.sum_apply,sectionAt,he]
  simp only [massOf,← Complex.re_sum,← trace_sum,← Matrix.mul_sum,hs,Matrix.mul_one]

theorem geometric_three (m n : ℕ) :
    ∑ j ∈ range (m+1+n), Real.exp (-|(j:ℝ)-m|) ≤ 3 := by
  have hh : Real.exp (-1) * 1 ≤ 1/2 := by
    rw [mul_one,Real.exp_neg,← one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp 1]
  have ht := untax (m:=m) (f:=fun _ => 1) (by simp) zero_le_one hh
    (by simp) (by simp) n
  simp only [one_mul,mul_one] at ht hh
  linarith only [ht,hh]

end Thermal

end Exciton
