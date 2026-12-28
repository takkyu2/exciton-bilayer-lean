module

public import Exciton.Penalty

/-! A weak hopping acts on all three raising operators by the Leibniz rule. -/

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

def Petite (S : I → Prop) (R : Op I) (U : ℝ) := ∀ (K : Op I) x, S x → ∀ p,
  Cost K 0 (bracket (bit x p) R) (U/100000000)

structure LocalWord (K : Op I) (S : I → Prop) (R A : Op I) (a b : ℝ) : Prop where
  grade : Graded S A
  size : Cost K 0 A a
  change : Cost K 0 (bracket A R) b

theorem Petite.letter (h : Petite S R U) (K : Op I) (hx : S x) (p : Bool) :
    LocalWord K S R (bit x p) 2 (U/100000000) :=
  ⟨Graded.bit hx p,Cost.bit x p,h K x hx p⟩

theorem LocalWord.mul {c d : ℝ} (ha : LocalWord K S R A a b) (hb : LocalWord K S R B c d) :
    LocalWord K S R (A*B) (a*c) (a*d+b*c) := by
  have ht : bracket (A*B) R = A * bracket B R + bracket A R * B := by
    change A*B*R-R*(A*B) = A*(B*R-R*B)+(A*R-R*A)*B
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
    abel
  refine ⟨ha.grade.mul hb.grade,ha.size.prod hb.size,?_⟩
  rw [ht]; exact (ha.size.prod hb.change).add (ha.change.prod hb.size)

theorem LocalWord.light (h : LocalWord K S R A a b) (hU : 0 < U)
    (ha : a ≤ 10) (hb : b ≤ U/512000) (ht : Tuned K A r) (hr : U/32 ≤ r) :
    Light (accelerate U • (K+R)) S A :=
  ht.light hU hr h.grade (h.size.mono ha) (h.change.mono (by linarith))

theorem Rates.excited (ha : Rates K x y a b) (hx : x ≠ y)
    (hr : Petite (siteSet x y) R U) (hU : 0 < U)
    (h₁ : U/32 ≤ a+U) (h₂ : U/32 ≤ b) (h₃ : U/32 ≤ a+b) :
    Raised (accelerate U • (K-U • localPenalty x y+R)) x y := by
  let W := K-U • localPenalty x y
  have ex (p : Bool) := hr.letter W (show siteSet x y x from Or.inl rfl) p
  have ey (p : Bool) := hr.letter W (show siteSet x y y from Or.inr rfl) p
  refine ⟨?_,?_,?_⟩
  · exact ((ex true).mul ((ey false).mul (ey true))).light hU (by norm_num) (by linarith)
      (ha.fst.gain (penalty_right hx) (penalty_left hx) U) h₁
  · exact ((ey true).mul ((ex false).mul (ex true))).light hU (by norm_num) (by linarith)
      (ha.snd.stay (penalty_right' ..) (penalty_left' ..) U) h₂
  exact ((ex true).mul (ey true)).light hU (by norm_num) (by linarith)
    (ha.both.stay (penalty_right₂ hx) (penalty_left₂ hx) U) h₃

theorem Raised.offset (h : Raised K x y) (a : ℝ) : Raised (K+a • 1) x y :=
  ⟨h.fst.offset a,h.snd.offset a,h.both.offset a⟩

end Exciton.Cold
