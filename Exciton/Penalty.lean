module

public import Exciton.Tuned

/-! The repulsion shifts exactly one of the two local one-particle levels. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Weak

variable {I : Type} [Fintype I] [DecidableEq I]
    {K A B D P F H R : Op I} {n m k : ℕ} {s t u M : ℝ} {x y z : I} {p : Bool}
    {f : Op I →ₗ[ℂ] ℂ} {S : I → Prop}

    {a b U r : ℝ}

def localPenalty (x y : I) := filled x * hollow y

theorem penalty_left (h : x ≠ y) : localPenalty x y * singleUp x y = singleUp x y := by
  rw [localPenalty,singleUp,← Matrix.mul_assoc,Matrix.mul_assoc (filled x),hollow_through h.symm,
    ← Matrix.mul_assoc,filled_up,Matrix.mul_assoc]
  conv_lhs => rhs; rhs; unfold hollow
  rw [← Matrix.mul_assoc (hollow y),hollow_down]
  rfl

theorem penalty_right (h : x ≠ y) : singleUp x y * localPenalty x y = 0 := by
  rw [localPenalty,singleUp,← Matrix.mul_assoc,← hollow_through h.symm,Matrix.mul_assoc (hollow y),
    up_filled,Matrix.mul_zero,Matrix.zero_mul]

theorem penalty_left' (x y : I) : localPenalty x y * singleUp y x = 0 := by
  rw [localPenalty,singleUp,← Matrix.mul_assoc,Matrix.mul_assoc (filled x),hollow_up,Matrix.mul_zero,
    Matrix.zero_mul]

theorem penalty_right' (x y : I) : singleUp y x * localPenalty x y = 0 := by
  rw [localPenalty,singleUp,← Matrix.mul_assoc,Matrix.mul_assoc (bit y true),hollow_filled,
    Matrix.mul_zero,Matrix.zero_mul]

theorem penalty_left₂ (h : x ≠ y) : localPenalty x y * doubleUp x y = 0 := by
  rw [localPenalty,doubleUp,Matrix.mul_assoc,← Matrix.mul_assoc (hollow y),hollow_through h.symm,
    Matrix.mul_assoc,hollow_up,Matrix.mul_zero,Matrix.mul_zero]

theorem penalty_right₂ (h : x ≠ y) : doubleUp x y * localPenalty x y = 0 := by
  rw [localPenalty,doubleUp,← Matrix.mul_assoc,Matrix.mul_assoc (bit x true),← filled_through h,
    ← Matrix.mul_assoc,up_filled,Matrix.zero_mul,Matrix.zero_mul]

structure Rates (K : Op I) (x y : I) (a b : ℝ) : Prop where
  fst : Tuned K (singleUp x y) a
  snd : Tuned K (singleUp y x) b
  both : Tuned K (doubleUp x y) (a+b)

theorem tuned_both (ha : Tuned K (bit x true) a) (hb : Tuned K (bit y true) b)
    (hs : Kᵀ = K) : Rates K x y a b := by
  refine ⟨?_,?_,ha.mul hb⟩
  · simpa only [singleUp,add_zero] using ha.mul (hb.hollow hs)
  simpa only [singleUp,add_zero] using hb.mul (ha.hollow hs)

theorem Light.minus (h : Light K S F) : Light K S (-F) := by
  obtain ⟨⟨z,hz,hd⟩,hg,hc⟩ := h
  refine ⟨⟨z,hz,?_⟩,?_,hc.neg⟩
  · have he : defect K (-F) z = -(defect K F z) := by
      rw [defect,defect,Matrix.mul_neg,Matrix.neg_mul,smul_neg]; abel
    rw [he]; exact hd.neg
  intro i p hi
  obtain ⟨w,hw,he⟩ := hg i p hi
  exact ⟨w,hw,by rw [Matrix.mul_neg,Matrix.neg_mul,smul_neg,he]⟩

theorem Raised.turn (h : Raised K x y) (hx : x ≠ y) : Raised K y x := by
  have he : siteSet y x = siteSet x y := by funext; simp [siteSet,or_comm]
  refine ⟨by rw [he]; exact h.snd,by rw [he]; exact h.fst,?_⟩
  rw [he,doubleUp,anticomm hx.symm]
  exact h.both.minus

end Exciton.Cold
