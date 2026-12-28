module

public import Exciton.Pass
public import Exciton.FockBasis

/-! Uniform bounds on all imaginary-time words and absence of partition function zeros. No Hermiticity is assumed here. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Filter Topology

variable {I : Type} [Fintype I] [DecidableEq I]
    {K A : Op I} {n : ℕ} {s β M N : ℝ}

def partition (K : Op I) (β : ℝ) := (exp (β • K)).trace

theorem Envelope.mono (h : Envelope K β M) (h' : M ≤ N) : Envelope K β N :=
  ⟨h.1.trans h',fun n A ha => (h.2 n A ha).trans (mul_le_mul_of_nonneg_right h' (by positivity))⟩

theorem uniform (hg : Gap K) (hβ : 2000 ≤ β) : Envelope K β ‖partition K β‖ := by
  let Z := ‖partition K β‖
  have hz : 0 ≤ Z := norm_nonneg _
  have ha : ∀ k : ℕ, Envelope K β (Z + coarse K β * (1/2)^k) := by
    intro k
    induction k with
    | zero => exact (coarse_bound ..).mono (by simp [hz])
    | succ k ih =>
      apply (improve hg ih hβ).mono
      refine max_le ?_ ?_
      · exact le_add_of_nonneg_right (mul_nonneg (coarse_bound K β).1 (by positivity))
      rw [pow_succ]
      linarith
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul (coarse K β)
  refine ⟨hz,fun n A hw => ?_⟩
  have he := (ht.const_add Z).mul_const ((2:ℝ)^n)
  rw [mul_zero,add_zero] at he
  exact ge_of_tendsto he (Eventually.of_forall fun k => (ha k).2 _ _ hw)

def blank (S : Finset I) : Op I :=
  diagonal fun s => if Disjoint S s then 1 else 0

theorem blank_cost (K : Op I) (S : Finset I) : Cost K 0 (blank S) (4^S.card) := by
  induction S using Finset.induction_on with
  | empty => simpa [blank] using Cost.one (K := K)
  | @insert x S hx ih =>
    have he : blank (insert x S) = blank S * (bit x false * bit x true) := by
      rw [show bit x true = bit x (!false) from rfl,bit_number,blank,blank,diagonal_mul_diagonal]
      congr 1
      ext s
      by_cases h : x ∈ s <;> simp [disjoint_insert_left,h]
    rw [he,card_insert_of_notMem hx,pow_succ]
    exact (ih.prod ((Cost.bit x false).prod (Cost.bit x true))).mono (by norm_num)

theorem blank_trace (A : Op I) : (A * blank univ).trace = A ∅ ∅ := by
  have hd (s : Finset I) : Disjoint univ s ↔ s = ∅ := by
    rw [disjoint_iff_inter_eq_empty,univ_inter]
  simp [trace,blank,mul_diagonal,mul_ite,hd]

theorem zero_free (hg : Gap K) (hβ : 2000 ≤ β) : partition K β ≠ 0 := by
  intro hz
  let W := exp (β • K)
  have hm := uniform hg hβ
  rw [hz,norm_zero] at hm
  have hv (s : Finset I) : ∀ (A : Op I) (a : ℝ), Cost K 0 A a → (W*A) ∅ s = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      intro A a ha
      have h := (ha.prod (blank_cost K univ)).insert hm (by linarith)
      rw [← Matrix.mul_assoc,blank_trace,zero_mul,norm_le_zero_iff] at h
      exact h
    | @insert x s hx ih =>
      intro A a ha
      have h := ih _ _ (ha.prod (Cost.bit x true))
      rw [← Matrix.mul_assoc,Orbital.bit_right] at h
      have hj : jw x s ≠ 0 := fun he => by simpa [he] using jw_sq x s
      simpa [flipAt,hx,hj] using h
  have h : ∀ s, W ∅ s = 0 := by
    intro s
    simpa using hv s _ _ Cost.one
  have hi : W * exp (-(β • K)) = 1 := by
    rw [show W = exp (β • K) from rfl,← Matrix.exp_add_of_commute _ _
      (Commute.refl _).neg_right,add_neg_cancel,exp_zero]
  have he := congrArg (fun B => B ∅ ∅) hi
  simp [Matrix.mul_apply,h] at he

end Exciton.Cold
