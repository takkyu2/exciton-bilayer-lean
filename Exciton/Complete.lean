module

public import Exciton.Thread

/-! Completeness of the zero-time words and quantitative contraction for matrix elements. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

variable {I : Type} [Fintype I] [DecidableEq I]
    {K A B D P : Op I} {n m k : ℕ} {s t u M : ℝ} {x : I} {f : Op I →ₗ[ℂ] ℂ}
open Filter Topology

theorem Deep.shrink (hm : Deep K f M) (hg : Gap K) (he : Ends K f)
    {a : ℝ} (h : Cost K 0 A a) : f A = 0 := by
  have ht (l : ℕ) : Deep K f (M*(3/4)^l) := by
    induction l with
    | zero => simpa using hm
    | succ l ih =>
      rw [pow_succ,← mul_assoc]
      exact ih.improve hg he
  have hl := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).const_mul M).mul_const a
  rw [mul_zero,zero_mul] at hl
  exact norm_le_zero_iff.mp (ge_of_tendsto hl (.of_forall fun l => (ht l).eval h))

def dot (s t : Finset I) : Op I := Matrix.single s t 1

theorem start_dot : dot (∅ : Finset I) ∅ = blank univ := by
  have hd (s : Finset I) : Disjoint univ s ↔ s = ∅ := by
    rw [disjoint_iff_inter_eq_empty,univ_inter]
  ext i j
  by_cases hi : i = ∅ <;> by_cases hj : j = ∅ <;>
    simp [dot,blank,diagonal_apply,hd,hi,hj,Ne.symm]

theorem feed_dot {s : Finset I} (t : Finset I) (hx : x ∉ s) :
    bit x true * dot s t = jw x s • dot (insert x s) t := by
  ext i j
  simp only [dot,Matrix.mul_apply,Matrix.single_apply,mul_ite,mul_one,mul_zero,Matrix.smul_apply,
    smul_eq_mul,ite_and]
  rw [sum_ite_eq]
  simp only [mem_univ,ite_true]
  rw [Orbital.bit_transpose]
  simp [bit,hx,flipAt,ite_and]
  split_ifs <;> simp_all

theorem left_dots (K : Op I) (s : Finset I) {t : Finset I}
    (h : ∃ a, Cost K 0 (dot ∅ t) a) : ∃ a, Cost K 0 (dot s t) a := by
  induction s using Finset.induction_on with
  | empty => exact h
  | @insert x s hx ih =>
    obtain ⟨a,ha⟩ := ih
    have ht := ((Cost.bit x true).prod ha).smul (jw x s)
    rw [feed_dot t hx,smul_smul,jw_sq,one_smul] at ht
    exact ⟨_,ht⟩

theorem dot_cost (K : Op I) (s t : Finset I) : ∃ a, Cost K 0 (dot s t) a := by
  apply left_dots
  obtain ⟨a,h⟩ := left_dots Kᵀ t (t := ∅) ⟨_,(start_dot (I := I)).symm ▸ blank_cost Kᵀ univ⟩
  have he : (dot t ∅)ᵀ = dot ∅ t := by
    ext; simp [dot,Matrix.single_apply,and_comm]
  have h' := h.turn
  rw [transpose_transpose,he] at h'
  exact ⟨_,h'⟩

theorem Deep.vanish (hm : Deep K f M) (hg : Gap K) (he : Ends K f) (A : Op I) : f A = 0 := by
  have ht (i j : Finset I) : f (dot i j) = 0 := by
    obtain ⟨_,h⟩ := dot_cost K i j
    exact hm.shrink hg he h
  have hh : A = ∑ i, ∑ j, A i j • dot i j := by
    ext; simp [Matrix.sum_apply,dot,Matrix.single_apply,ite_and]
  rw [hh]
  simp [map_sum,ht]

theorem Run.change {L : Op I} (h : Word K n s A) (hs : s = 0) : Word L n s A := by
  induction h with
  | delay v hv =>
    subst v
    simpa using (Run.unit (K := L) (P := fun _ _ => True))
  | leaf => exact letter ..
  | mul hx hy ih ik =>
    have := hx.nonneg
    have := hy.nonneg
    exact (ih (by linarith)).mul (ik (by linarith))

theorem Cost.change {L : Op I} {a : ℝ} (h : Cost K 0 A a) : Cost L 0 A a :=
  ⟨h.1,fun g c hc h' => h.2 g c hc fun n X hx => h' n X (hx.change rfl)⟩

theorem Low.offset (h : Low K) (a : ℝ) : Low (K + a • (1 : Op I)) := by
  intro i
  obtain ⟨z,hz,hd⟩ := h i
  refine ⟨z,hz,?_⟩
  have he : defect (K+a • 1) (bit i true) z = defect K (bit i true) z := by
    rw [defect,defect,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,one_mul,
      mul_one,add_sub_add_right_eq_sub]
  rw [he]
  exact hd.change

theorem Gap.offset (h : Gap K) (a : ℝ) : Gap (K + a • (1 : Op I)) := by
  refine ⟨h.1.offset a,?_⟩
  rw [transpose_add,transpose_smul,transpose_one]
  exact h.2.offset a

end Exciton.Cold
