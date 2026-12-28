module

public import Exciton.Sweep

/-! A full pass, a collision of like fields, and the cost of crossing one opposite field in the same mode. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

variable {I : Type} [Fintype I] [DecidableEq I]
    {K A B D : Op I} {n m k : ℕ} {s t β u M : ℝ} {x : I}

theorem slide_far (hg : Low K) (hm : Envelope K β M)
    (ha : Clean K x n s A) (hb : Word K m t B) (he : s+t = β) (hs : 1000 ≤ s) :
    ‖(A * bit x true * B).trace‖ ≤ M * 2^(n+m) * (5/16) := by
  obtain ⟨r,hr,_,hr',h⟩ := slide_trace hg hm ha hb he
  have hw := (ha.word.left x true).mul hb
  rw [he,show n+1+m = n+m+1 by omega] at hw
  have ht := mul_le_mul (hr' hs) (hm.2 _ _ hw) (norm_nonneg _) (by norm_num)
  rw [pow_succ] at ht
  linarith

theorem twin_up (hg : Low K) (hm : Envelope K β M)
    (ha : Clean K x n s A) (hb : Word K m t B) (he : s+t = β) :
    ‖(A * bit x true * B * bit x true).trace‖ ≤ M * 2^(n+m+1) / 16 := by
  obtain ⟨r,_,_,_,h⟩ := slide_trace hg hm ha (hb.right x true) he
  have hz : (bit x true * A * (B * bit x true)).trace = 0 := by
    rw [← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,
      bit_square,Matrix.zero_mul,Matrix.zero_mul,trace_zero]
  rw [hz,norm_zero,mul_zero,add_zero,← Matrix.mul_assoc,← Nat.add_assoc] at h
  exact h

theorem twin_down (hg : Gap K) (hm : Envelope K β M)
    (ha : Clean K x n s A) (hb : Word K m t B) (he : s+t = β) :
    ‖(A * bit x false * B * bit x false).trace‖ ≤ M * 2^(n+m+1) / 16 := by
  have ht := twin_up hg.2 hm.turn ha.turn hb.turn he
  rw [← trace_transpose]
  simp only [transpose_mul,bit_transpose,Bool.not_false]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_comm]
  simpa only [Matrix.mul_assoc] using ht

theorem cross_one (hg : Low K) (hm : Envelope K β M)
    (ha : Clean K x n s A) (hb : Word K m t B) (he : s+t = β)
    (hnext : ‖(B * bit x true * bit x false * A).trace‖ ≤ M * 2^(n+m) * (5/8)) :
    ‖(A * bit x true * (B * bit x false)).trace‖ ≤ M * 2^(n+m+1) := by
  obtain ⟨r,_,hr',_,h⟩ := slide_trace hg hm ha (hb.right x false) he
  have hi : (bit x true * A * (B * bit x false)).trace =
      (A * B).trace - (B * bit x true * bit x false * A).trace := by
    have h₀ : bit x false * bit x true = 1 - bit x true * bit x false :=
      eq_sub_of_add_eq (bit_unit x false)
    rw [← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,
      h₀,Matrix.sub_mul,one_mul,Matrix.sub_mul,trace_sub,
      trace_mul_cycle (bit x true * bit x false) A B,← Matrix.mul_assoc]
  rw [hi,← Nat.add_assoc,pow_succ] at h
  have h₁ := ha.word.mul hb
  rw [he] at h₁
  have h₂ := (norm_sub_le (A*B).trace (B * bit x true * bit x false * A).trace).trans
    (add_le_add (hm.2 _ _ h₁) hnext)
  have h₃ := (mul_le_of_le_one_left (norm_nonneg _) hr').trans h₂
  rw [pow_succ]
  have hp : 0 ≤ M * 2^(n+m) := mul_nonneg hm.1 (by positivity)
  linarith

end Exciton.Cold
