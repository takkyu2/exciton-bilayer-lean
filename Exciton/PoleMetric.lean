module

public import Exciton.PoleResult

/-! Orthogonality and norm contraction of the rectangular contact projection. -/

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


def hsPair (A B : Matrix X Y ℂ) := (A * Bᴴ).trace.re
def sizeSq (A : Matrix X Y ℂ) := hsPair A A

omit [DecidableEq X] [DecidableEq Y] in
theorem sizeSq_eq (A : Matrix X Y ℂ) : sizeSq A = ∑ x, ∑ y, ‖A x y‖^2 := by
  simp only [sizeSq,hsPair,trace,diag_apply,Matrix.mul_apply,Complex.re_sum,
    conjTranspose_apply,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

omit [DecidableEq X] [DecidableEq Y] in
theorem sizeSq_nonneg (A : Matrix X Y ℂ) : 0 ≤ sizeSq A := by
  rw [sizeSq_eq]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq X] [DecidableEq Y] in
theorem sizeSq_zero (ha : sizeSq C ≤ 0) : C = 0 := by
  ext x y
  have ht := le_antisymm ha (sizeSq_nonneg C)
  rw [sizeSq_eq] at ht
  have he := (sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ =>
    sq_nonneg _)).mp ht x (mem_univ _)
  simpa using (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp he y (mem_univ _)

omit [DecidableEq X] [DecidableEq Y] in
theorem hs_symm (A B : Matrix X Y ℂ) : hsPair A B = hsPair B A := by
  rw [hsPair,hsPair,← Complex.conj_re (A * Bᴴ).trace,← Complex.star_def,← trace_conjTranspose,
    conjTranspose_mul,conjTranspose_conjTranspose]

omit [DecidableEq X] [DecidableEq Y] in
theorem sizeSq_sub (A B : Matrix X Y ℂ) (s : ℝ) :
    sizeSq (A - s • B) = sizeSq A + s^2 * sizeSq B - 2*s*hsPair A B := by
  have hh := hs_symm A B
  unfold sizeSq hsPair at *
  simp only [conjTranspose_sub,conjTranspose_smul,star_trivial,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.smul_mul,Matrix.mul_smul,trace_sub,trace_smul,Complex.sub_re,Complex.smul_re,
    smul_eq_mul,hh]
  ring

theorem restrict_twice (g : Net X E) (f : Net Y R) (C : Matrix X Y ℂ) :
    restricted g f (restricted g f C) = restricted g f C := by
  rw [restricted,restricted,← Matrix.mul_assoc,← Matrix.mul_assoc,(zero_cut g).square,
    Matrix.mul_assoc _ (zeroBand f), (zero_cut f).square]

theorem restrict_pair (g : Net X E) (f : Net Y R) (C B : Matrix X Y ℂ) :
    hsPair (restricted g f C) B = hsPair C (restricted g f B) := by
  simp only [hsPair,restricted,conjTranspose_mul,(zero_cut _).adj.eq,Matrix.mul_assoc]
  rw [trace_mul_comm (zeroBand g)]
  simp only [Matrix.mul_assoc]

theorem restrict_size (g : Net X E) (f : Net Y R) (C : Matrix X Y ℂ) :
    sizeSq (restricted g f C) ≤ sizeSq C := by
  have ht := sizeSq_nonneg (C - (1:ℝ) • restricted g f C)
  have he : hsPair C (restricted g f C) = sizeSq (restricted g f C) := by
    rw [sizeSq,restrict_pair,restrict_twice]
  rw [sizeSq_sub,he] at ht
  linarith

end Fermi

end Exciton
