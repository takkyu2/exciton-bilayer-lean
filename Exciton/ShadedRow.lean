module

public import Exciton.WordShade

/-! Inhomogeneous costs in a prescribed product, and a reflection bound within one layer. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Ribbon

open Embed Cold Virtual Magnet Circuit Thermal Cascade
open scoped ComplexOrder MatrixOrder ComplexConjugate
open Filter Topology
variable {I : Type} [Fintype I] [DecidableEq I]
    {A B C H S : Mat I} {k n m : ℕ} {b c u v τ : ℝ}

theorem shade_product (hk : 0 < k) (hn : 0 < n)
    {s : Finset (Mat I)} (hw : A ∈ Board.words s n) (hs : ∀ B ∈ s, shade (k*n) B ≤ b) :
    shade k A ≤ b := by
  classical
  let u := s ∪ s.image Matrix.conjTranspose
  have hu : Board.Stable u := by
    intro M hm
    rcases mem_union.mp hm with hm|hm
    · exact mem_union_right _ (mem_image_of_mem _ hm)
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hm
    rw [conjTranspose_conjTranspose]
    exact mem_union_left _ hX
  have hi (m : ℕ) (A : Mat I) (hw : A ∈ Board.words s m) : A ∈ Board.words u m := by
    induction m generalizing A with
    | zero => exact hw
    | succ m ih =>
      obtain ⟨x,hx,y,hy,rfl⟩ := Board.succ.mp hw
      exact Board.succ.mpr ⟨_,mem_union_left _ hx,_,ih y hy,rfl⟩
  have hj := hi n A hw
  have ha := Board.combine hj (Board.reflect hu hj)
  have ht (r : ℕ) : (A * Aᴴ)^r ∈ Board.words u (r*n+r*n) := by
    induction r with
    | zero => simp [Board.words]
    | succ r ih =>
      rw [show (r+1)*n+(r+1)*n=r*n+r*n+(n+n) by ring,pow_succ]
      exact Board.combine ih ha
  refine shade_words (Nat.mul_pos hk hn) (ht k) ?_
  intro M hm
  rcases mem_union.mp hm with hm|hm
  · exact hs M hm
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hm
  exact (shade_adj (k*n) X).trans_le (hs X hX)

theorem row_smul {V : Fin n → Mat I} (x : Fin n → ℝ) :
    Cascade.row (fun j => Real.exp (x j) • V j) = Real.exp (∑ j, x j) • Cascade.row V := by
  induction n with
  | zero => simp [Cascade.row]
  | succ n ih =>
    rw [Cascade.row,Cascade.row,Fin.sum_univ_succ,Real.exp_add,mul_smul,
      Matrix.smul_mul]
    erw [ih (V:=Fin.tail V) (Fin.tail x),Matrix.mul_smul]
    rfl

theorem row_bound {V : Fin n → Mat I} (he : n = k+k) (hk : 0 < k)
    {x : Fin n → ℝ} (hv : ∀ j, shade k (V j) ≤ Real.exp (n*x j) * b) (hc : ‖C‖ ≤ 1) :
    ‖(C * Cascade.row V).trace‖ ≤ Real.exp (∑ j, x j) * b := by
  have hh (j) : shade k (Real.exp (-x j) • V j) ≤ b := by
    rw [shade_exp,← he,mul_neg,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    exact hv j
  have ht := test_abs he hk hh hc
  rw [row_smul,Matrix.mul_smul,trace_smul,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,
    sum_neg_distrib,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)] at ht
  exact ht

end Ribbon

end Exciton
