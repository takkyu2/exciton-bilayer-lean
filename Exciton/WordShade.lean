module

public import Exciton.Shade

/-! Bounds on arbitrary words of length twice the index of a Schatten moment. -/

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

open Classical Board

theorem shade_words (h : 0 < k) {s : Finset (Mat I)} (hw : A ∈ words s (k+k))
    (hs : ∀ B ∈ s, shade k B ≤ b) : A.trace.re ≤ b := by
  let u := s ∪ s.image Matrix.conjTranspose
  have hu : Stable u := by
    intro M hm
    rcases mem_union.mp hm with hm|hm
    · exact mem_union_right _ (mem_image_of_mem _ hm)
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hm
    rw [conjTranspose_conjTranspose]
    exact mem_union_left _ hX
  have hi (n : ℕ) (A : Mat I) (hw : A ∈ words s n) : A ∈ words u n := by
    induction n generalizing A with
    | zero => exact hw
    | succ n ih =>
      obtain ⟨x,hx,y,hy,rfl⟩ := Board.succ.mp hw
      exact Board.succ.mpr ⟨_,mem_union_left _ hx,_,ih y hy,rfl⟩
  obtain ⟨M,hm,he⟩ := Board.maximum hu h (hi _ A hw)
  refine he.trans ?_
  rcases mem_union.mp hm with hm|hm
  · exact hs M hm
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hm
  exact (shade_adj k X).trans_le (hs X hX)

theorem word_row {s : Finset (Mat I)} {V : Fin n → Mat I} (hv : ∀ j, V j ∈ s) :
    Cascade.row V ∈ words s n := by
  induction n with
  | zero => exact Board.zero
  | succ n ih =>
    exact Board.succ.mpr ⟨_,hv 0,_,ih (V:=Fin.tail V) (fun j => hv _),rfl⟩

theorem test_trace {V : Fin n → Mat I} (he : n = k+k) (hk : 0 < k)
    (hv : ∀ j, shade k (V j) ≤ b) (hc : ‖C‖ ≤ 1) : (C * Cascade.row V).trace.re ≤ b := by
  cases n with
  | zero => omega
  | succ n =>
    let s := insert (C * V 0) (univ.image (Fin.tail V))
    have hw : C * Cascade.row V ∈ words s (n+1) := by
      rw [Cascade.row,← Matrix.mul_assoc]
      exact Board.succ.mpr ⟨_,mem_insert_self ..,_,word_row (V:=Fin.tail V)
        (fun j => mem_insert_of_mem (mem_image_of_mem _ (mem_univ j))),rfl⟩
    have he' : Board.words s (n+1) = Board.words s (k+k) := congrArg _ he
    rw [he'] at hw
    refine shade_words hk hw ?_
    intro M hm
    rcases mem_insert.mp hm with rfl|hm
    · exact (shade_left k hc _).trans (hv _)
    obtain ⟨j,_,rfl⟩ := mem_image.mp hm
    exact hv _

theorem test_abs {V : Fin n → Mat I} (he : n = k+k) (hk : 0 < k)
    (hv : ∀ j, shade k (V j) ≤ b) (hc : ‖C‖ ≤ 1) : ‖(C * Cascade.row V).trace‖ ≤ b := by
  let x := (C * Cascade.row V).trace
  let z := conj x / ↑‖x‖
  have hz : ‖z‖ ≤ 1 := by
    rw [show z = conj x / ↑‖x‖ from rfl,norm_div,RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
    exact div_self_le_one _
  have hr := test_trace he hk hv (C:=z • C)
    (by rw [norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans hc)
  rw [Matrix.smul_mul,trace_smul,smul_eq_mul] at hr
  have hh : z*x = ↑‖x‖ := by
    rw [show z = conj x / ↑‖x‖ from rfl,div_mul_eq_mul_div,mul_comm,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Complex.ofReal_pow,pow_two]
    by_cases h : x = 0
    · simp [h]
    exact mul_div_cancel_left₀ _ (by simp [h])
  exact le_trans (le_of_eq (congrArg Complex.re hh).symm) hr

end Ribbon

end Exciton
