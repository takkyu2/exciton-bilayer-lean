module

public import Exciton.Bridges

/-! Positive products of heat evolutions and a real positive semidefinite quadratic form on arbitrary one-species operators. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Spread

open scoped ComplexConjugate Kronecker ComplexOrder
open Filter Topology
variable {I : Type} [Fintype I] [DecidableEq I]
    {R S T : Mat (I × I)} {A B P : Mat I} {a b r t : ℝ}

def Positive (R : Mat (I × I)) := ∀ A : Mat I, 0 ≤ (R * cross A A).trace

theorem start : Positive (1 : Mat (I × I)) := by
  intro A
  rw [Matrix.one_mul,trace_cross,Complex.mul_conj]
  exact ⟨Complex.normSq_nonneg _,rfl⟩

omit [DecidableEq I] in
theorem Positive.attach (h : Positive R) (A : Mat I) : Positive (R * cross A A) := by
  intro B
  rw [Matrix.mul_assoc,cross_mul]
  exact h _

theorem Positive.trace (h : Positive R) : 0 ≤ R.trace.re := by
  have e := h 1
  rw [cross_one,mul_one] at e
  exact e.1

variable {J : Type} [Fintype J]

theorem Positive.step (h : Positive R) (K : Mat I) (Q : J → Mat I)
    (hr : 0 ≤ r) (ht : 0 ≤ t) : Positive (R * timeStep K K Q r t) := by
  intro A
  rw [timeStep_kernel]
  exact add_nonneg (h _) (smul_nonneg (mul_nonneg ht hr) (sum_nonneg fun _ _ => h _))

variable [Nonempty I]
theorem Positive.evolve (h : Positive R) (K : Mat I) (Q : J → Mat I)
    (hr : 0 ≤ r) (ht : 0 ≤ t) : Positive (R * exp (t • generator K K Q r)) := by
  have he : t • generator K K Q r = generator (t • K) (t • K) Q (t*r) := by
    simp only [generator,cross,bar_smul,smul_kronecker,kronecker_smul,smul_add,smul_smul]
  rw [he]
  let T := fun n => timeStep (t • K) (t • K) Q (t*r) (dt n)
  have hn (n k : ℕ) : Positive (R * T n ^ k) := by
    induction k with
    | zero => rwa [pow_zero,mul_one]
    | succ k ih =>
      rw [pow_succ,← Matrix.mul_assoc]
      exact ih.step _ _ (mul_nonneg ht hr) (by unfold dt; positivity)
  intro A
  have hc := (timeStep_limit (t • K) (t • K) Q (t*r)).const_mul R
  exact ge_of_tendsto ((continuous_id.matrix_trace.tendsto _).comp (hc.mul_const (cross A A)))
    (.of_forall fun n => hn n n A)

omit [Nonempty I] in
def mixed (R : Mat (I × I)) (A B : Mat I) := (R * cross A B).trace.re / R.trace.re
abbrev score (R : Mat (I × I)) (A : Mat I) := mixed R A A

omit [DecidableEq I] [Nonempty I] in
theorem Positive.score_nonneg (h : Positive R) (hr : 0 < R.trace.re) (A : Mat I) :
    0 ≤ score R A := div_nonneg (h A).1 hr.le

omit [DecidableEq I] [Nonempty I] in
theorem mixed_lin (R : Mat (I × I)) (t : ℝ) (A B : Mat I) :
    score R (t • A + B) =
      t^2 * score R A + t * (mixed R A B + mixed R B A) + score R B := by
  simp only [score,mixed,cross,bar_add,bar_smul,add_kronecker,kronecker_add,
    smul_kronecker,kronecker_smul,Matrix.mul_add,Matrix.mul_smul,trace_add,trace_smul,
    Complex.add_re,Complex.smul_re,smul_eq_mul]
  ring

omit [DecidableEq I] [Nonempty I] in
theorem Positive.symmetry (h : Positive R) (A B : Mat I) : mixed R A B = mixed R B A := by
  have e := (h (Complex.I • A + B)).2
  have e₁ := (h A).2
  have e₂ := (h B).2
  simp only [cross,bar_add,bar_csmul,add_kronecker,kronecker_add,smul_kronecker,
    kronecker_smul,Matrix.mul_add,Matrix.mul_smul,trace_add,trace_smul,Complex.add_im,
    smul_eq_mul,Complex.conj_I,neg_mul,Complex.neg_im,Complex.I_mul_im,Complex.add_re,Complex.I_mul_re] at e
  unfold mixed
  congr 1
  simp only [cross,Complex.zero_im] at *
  linarith

omit [DecidableEq I] [Nonempty I] in
theorem Positive.schwarz (h : Positive R) (hr : 0 < R.trace.re) (A B : Mat I) :
    mixed R A B ^ 2 ≤ score R A * score R B := by
  have ht (s : ℝ) : 0 ≤ s^2 * score R A + s * (2*mixed R A B) + score R B := by
    have he := h.score_nonneg hr (s • A + B)
    rwa [mixed_lin,h.symmetry B A,← two_mul] at he
  have he := discrim_le_zero (a := score R A) (b := 2*mixed R A B) (c := score R B)
    (fun s => by nlinarith [ht s])
  unfold discrim at he
  nlinarith

omit [DecidableEq I] [Nonempty I] in
theorem score_scale (R : Mat (I × I)) (s : ℝ) (A : Mat I) :
    score R (s • A) = s^2 * score R A := by
  simp only [score,mixed,cross,bar_smul,smul_kronecker,kronecker_smul,
    Matrix.mul_smul,trace_smul,Complex.smul_re,smul_eq_mul]
  ring

omit [Nonempty I] in
theorem score_upper (h : S.IsHermitian) (hr : 0 < (exp S).trace.re)
    (ha : Bound A a) (ha' : 0 ≤ a) : score (exp S) A ≤ a^2 := by
  rw [score,mixed,div_le_iff₀ hr,sq]
  exact (Complex.re_le_norm _).trans (symmetric_insertion (ha.cross ha ha') h)


omit [DecidableEq I] [Nonempty I] in
theorem score_adj (h : R.IsHermitian) (A : Mat I) : score R Aᴴ = score R A := by
  have he := congrArg Complex.re (trace_conjTranspose (R * cross A A))
  rw [conjTranspose_mul,h.eq,trace_mul_comm,cross,conjTranspose_kronecker,← bar_adj,
    Complex.star_def,Complex.conj_re] at he
  exact congrArg (· / R.trace.re) he

omit [DecidableEq I] [Nonempty I] in
theorem Positive.sub (h : Positive R) (hr : 0 < R.trace.re) (A B : Mat I) :
    score R (A-B) ≤ 2 * (score R A + score R B) := by
  have h₁ := h.score_nonneg hr ((1:ℝ) • A + B)
  have h₂ := mixed_lin R (-1) B A
  rw [mixed_lin] at h₁
  rw [neg_smul,one_smul,add_comm,← sub_eq_add_neg] at h₂
  linarith

end Spread

end Exciton
