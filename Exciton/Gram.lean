module

public import Exciton.ProductLimit

/-! Reflection positivity without any assumption on the signs of fermionic paths. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

open Filter Topology NormedSpace
open scoped ComplexOrder Matrix.Norms.Operator
variable {I J X : Type}

def bar (A : Mat I) : Mat I := A.map (starRingEnd ℂ)
@[simp] theorem bar_apply (A : Mat I) (i j : I) : bar A i j = conj (A i j) := rfl

@[simp] theorem bar_bar (A : Mat I) : bar (bar A) = A := by ext; simp
@[simp] theorem bar_one [DecidableEq I] : bar (1 : Mat I) = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply,h]
@[simp] theorem bar_add (A B : Mat I) : bar (A+B) = bar A + bar B := by ext; simp
@[simp] theorem bar_neg (A : Mat I) : bar (-A) = -bar A := by ext; simp
@[simp] theorem bar_sub (A B : Mat I) : bar (A-B) = bar A - bar B := by ext; simp
@[simp] theorem bar_mul [Fintype I] (A B : Mat I) : bar (A*B) = bar A * bar B := by
  ext; simp [Matrix.mul_apply]
@[simp] theorem bar_smul (a : ℝ) (A : Mat I) : bar (a • A) = a • bar A := by ext; simp
@[simp] theorem bar_csmul (a : ℂ) (A : Mat I) : bar (a • A) = conj a • bar A := by ext; simp
@[simp] theorem bar_adj (A : Mat I) : bar Aᴴ = (bar A)ᴴ := by ext; simp
@[simp] theorem bar_trace [Fintype I] (A : Mat I) : (bar A).trace = conj A.trace := by
  simp [trace]
@[simp] theorem bar_sum (s : Finset X) (A : X → Mat I) :
    bar (∑ x ∈ s, A x) = ∑ x ∈ s, bar (A x) := by ext; simp [Matrix.sum_apply]

def cross (A B : Mat I) : Mat (I × I) := A ⊗ₖ bar B

theorem cross_mul [Fintype I] (A B C D : Mat I) :
    cross A B * cross C D = cross (A*C) (B*D) := by
  rw [cross,cross,cross,bar_mul,mul_kronecker_mul]

@[simp] theorem cross_one [DecidableEq I] : cross (1 : Mat I) 1 = 1 := by
  rw [cross,bar_one,one_kronecker_one]

theorem cross_smul (a b : ℂ) (A B : Mat I) :
    cross (a • A) (b • B) = (a * conj b) • cross A B := by
  rw [cross,cross,bar_csmul,smul_kronecker,kronecker_smul,smul_smul]

theorem trace_cross [Fintype I] (A B : Mat I) :
    (cross A B).trace = A.trace * conj B.trace := by
  rw [cross,trace_kronecker,bar_trace]

variable [Fintype I] [Fintype J]

/-- Joint test on several one-layer systems. -/
def Gram (R : J → J → Mat (I × I)) : Prop :=
  ∀ D : J → Mat I, 0 ≤ ∑ i, ∑ j, (R i j * cross (D i) (D j)).trace

theorem Gram.one [DecidableEq I] : Gram (fun _ _ : J => (1 : Mat (I × I))) := by
  intro D
  simp only [one_mul,trace_cross,← Finset.mul_sum,← Finset.sum_mul,← map_sum]
  rw [Complex.mul_conj]
  exact ⟨Complex.normSq_nonneg _,rfl⟩

variable [Fintype X] [DecidableEq I]

def generator (K L : Mat I) (P : X → Mat I) (r : ℝ) : Mat (I × I) :=
  cross K 1 + cross 1 L + r • ∑ x, cross (P x) (P x)

def timeStep (K L : Mat I) (P : X → Mat I) (r t : ℝ) :=
  (1 : Mat (I × I)) + t • generator K L P r + (t*t) • cross K L

omit [Fintype I] in
theorem timeStep_eq (K L : Mat I) (P : X → Mat I) (r t : ℝ) :
    timeStep K L P r t =
    cross (1 + t • K) (1 + t • L) + (t*r) • ∑ x, cross (P x) (P x) := by
  simp only [timeStep,generator,cross,bar_add,bar_one,bar_smul,add_kronecker,
    kronecker_add,smul_kronecker,kronecker_smul,one_kronecker_one,smul_add,smul_smul]
  abel

theorem timeStep_kernel (K L D E : Mat I) (P : X → Mat I) (R : Mat (I × I)) (r t : ℝ) :
    (R * timeStep K L P r t * cross D E).trace =
      (R * cross ((1 + t • K) * D) ((1 + t • L) * E)).trace +
        (t*r) • ∑ x, (R * cross (P x * D) (P x * E)).trace := by
  rw [timeStep_eq,Matrix.mul_assoc,add_mul,cross_mul,Matrix.smul_mul,Finset.sum_mul,
    mul_add,Matrix.mul_smul,Finset.mul_sum,trace_add,trace_smul,trace_sum]
  simp only [cross_mul]

theorem sum_kernel {a b : J → J → ℂ} {f : X → J → J → ℂ}
    {t : ℝ} (ht : 0 ≤ t) (e : ∀ i j, a i j = b i j + t • ∑ x, f x i j)
    (hb : 0 ≤ ∑ i, ∑ j, b i j)
    (hf : ∀ x, 0 ≤ ∑ i, ∑ j, f x i j) :
    0 ≤ ∑ i, ∑ j, a i j := by
  simp only [e,sum_add_distrib,← Finset.smul_sum]
  refine add_nonneg hb (smul_nonneg ht ?_)
  have sw (i : J) : (∑ j, ∑ x, f x i j) = ∑ x, ∑ j, f x i j := sum_comm
  simp_rw [sw]
  rw [sum_comm]
  exact sum_nonneg fun x _ => hf x

theorem Gram.step {R : J → J → Mat (I × I)} (h : Gram R)
    (K : J → Mat I) (P : X → Mat I) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    Gram (fun i j => R i j * timeStep (K i) (K j) P r t) := by
  intro D
  exact sum_kernel (t := t*r) (b := fun i j =>
      (R i j * cross ((1 + t • K i) * D i) ((1 + t • K j) * D j)).trace)
    (f := fun x i j => (R i j * cross (P x * D i) (P x * D j)).trace)
    (mul_nonneg ht hr) (fun i j => timeStep_kernel ..)
    (h (fun i => (1 + t • K i) * D i)) (fun x => h (fun i => P x * D i))

theorem Gram.power (K : J → Mat I) (P : X → Mat I) {r t : ℝ}
    (hr : 0 ≤ r) (ht : 0 ≤ t) (n : ℕ) :
    Gram (fun i j => timeStep (K i) (K j) P r t ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact Gram.one
  | succ n ih => simp only [pow_succ]; exact ih.step K P hr ht

theorem timeStep_limit [Nonempty I] (K L : Mat I) (P : X → Mat I) (r : ℝ) :
    Tendsto (fun n => timeStep K L P r (dt n) ^ n) atTop (𝓝 (exp (generator K L P r))) := by
  apply product_limit (f := timeStep K L P r)
  · have hi := hasDerivAt_id' (𝕜 := ℝ) (0 : ℝ)
    simpa [timeStep] using!
      (((hi.smul_const (generator K L P r)).const_add (1 : Mat (I × I))).add
        ((hi.mul hi).smul_const (cross K L)))
  · simp [timeStep]

theorem gram_exp [Nonempty I] (K : J → Mat I) (P : X → Mat I) {r : ℝ} (hr : 0 ≤ r) :
    Gram (fun i j => exp (generator (K i) (K j) P r)) := by
  intro D
  have h : Tendsto (fun n => ∑ i, ∑ j,
      (timeStep (K i) (K j) P r (dt n) ^ n * cross (D i) (D j)).trace)
      atTop (𝓝 (∑ i, ∑ j,
      (exp (generator (K i) (K j) P r) * cross (D i) (D j)).trace)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (continuous_id.matrix_trace.tendsto _).comp
        ((timeStep_limit (K i) (K j) P r).mul_const _)
  exact ge_of_tendsto h (Eventually.of_forall fun n =>
    Gram.power K P hr (show 0 ≤ dt n by unfold dt; positivity) n D)

end Exciton
