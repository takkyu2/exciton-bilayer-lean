module

public import Exciton.ProductLimit
public import Exciton.TraceBoard
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Exponential insertion bound via reflection and the Lie product limit.
Adapted to complex matrices with absolute row and column bounds from
quantum_bkt/QXY/SymmetricPart.lean (Kou Misaki, Apache-2.0). -/

@[expose] public section
noncomputable section

open Classical Filter Topology Matrix NormedSpace Finset
open scoped Matrix.Norms.Operator

namespace Exciton

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Matrix I I ℂ} {r : ℝ}

theorem trace_switch_pow (A B : Matrix I I ℂ) (k : ℕ) :
    ((A*B)^k).trace = ((B*A)^k).trace := by
  cases k with
  | zero => simp
  | succ k =>
    have h : SemiconjBy A (B*A) (A*B) := (mul_assoc ..).symm
    rw [pow_succ, ← mul_assoc, ← (h.pow_right k).eq, mul_assoc, trace_mul_comm,
      mul_assoc, pow_succ]

theorem trace_long (A : Matrix I I ℂ) (k : ℕ) (hk : 0 < k) :
    (A^k * (A^k)ᴴ).trace.re ≤ ((A * Aᴴ)^k).trace.re := by
  let s : Finset (Matrix I I ℂ) := {A,Aᴴ}
  have hs : Board.Stable s := by
    intro a ha
    simp only [s, mem_insert, mem_singleton] at ha ⊢
    rcases ha with rfl | rfl <;> simp
  have h : A ∈ s := by simp [s]
  have w := Board.power h k
  obtain ⟨a,ha,e⟩ := Board.maximum hs hk (Board.combine w (Board.reflect hs w))
  simp only [s, mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact e
  · rwa [conjTranspose_conjTranspose, trace_switch_pow] at e

theorem product_exp [Nonempty I] (A B : Matrix I I ℂ) :
    Tendsto (fun k => (exp (dt k • A) * exp (dt k • B)) ^ k)
      atTop (𝓝 (exp (A + B))) := by
  apply product_limit (f := fun t : ℝ => exp (t • A) * exp (t • B))
  · simpa using! (hasDerivAt_exp_smul_const A (0 : ℝ)).fun_mul (hasDerivAt_exp_smul_const B 0)
  · simp

theorem split_exp [Nonempty I] (A : Matrix I I ℂ) :
    (exp A * (exp A)ᴴ).trace.re ≤ (exp (A + Aᴴ)).trace.re := by
  have ht := ((Complex.continuous_re.comp continuous_id.matrix_trace).tendsto _).comp (product_exp A Aᴴ)
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have h : exp (dt k • A) ^ k = exp A := by
    rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, dt,
      mul_inv_cancel₀ (by positivity : (k : ℝ) ≠ 0), one_smul]
  have e := trace_long (exp (dt k • A)) k hk
  rw [h, ← Matrix.exp_conjTranspose (dt k • A), conjTranspose_smul,star_trivial] at e
  exact e

def Bound (M : Mat I) (a : ℝ) : Prop :=
  (∀ p, ∑ q, ‖M p q‖ ≤ a) ∧ ∀ q, ∑ p, ‖M p q‖ ≤ a

omit [Fintype I] [DecidableEq I] in
theorem gram_entry (A : Mat I) (i j : I) :
    (A i j * (Aᴴ j i)).re = ‖A i j‖ ^ 2 := by
  rw [conjTranspose_apply,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

omit [DecidableEq I] in
theorem sandwich_bound (h : Bound B r) (A : Mat I) (i : I) :
    2 * ‖(A * B * A) i i‖ ≤ r * (((A*Aᴴ) i i).re + ((Aᴴ*A) i i).re) := by
  have h₁ (p q : I) :
      2 * ‖(A i p * B p q) * A q i‖ ≤ ‖A i p‖ ^ 2 * ‖B p q‖ + ‖A q i‖ ^ 2 * ‖B p q‖ := by
    rw [norm_mul,norm_mul]
    nlinarith [mul_nonneg (sq_nonneg (‖A i p‖ - ‖A q i‖)) (norm_nonneg (B p q))]
  have h₂ (q : I) : (Aᴴ i q * A q i).re = ‖A q i‖ ^ 2 := by
    rw [mul_comm,gram_entry]
  simp only [Matrix.mul_apply,Complex.re_sum,gram_entry,h₂,Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (sum_le_sum fun q _ => norm_sum_le _ _)) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  simp only [Finset.mul_sum]
  refine (sum_le_sum (fun q _ => sum_le_sum (fun p _ => h₁ p q))).trans ?_
  simp only [Finset.sum_add_distrib]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, sum_comm]
  refine add_le_add (sum_le_sum fun p _ => ?_) (sum_le_sum fun q _ => ?_)
  · rw [← Finset.mul_sum,mul_comm r]
    exact mul_le_mul_of_nonneg_left (h.1 p) (sq_nonneg _)
  · rw [← Finset.mul_sum,mul_comm r]
    exact mul_le_mul_of_nonneg_left (h.2 q) (sq_nonneg _)

omit [DecidableEq I] in
theorem trace_sandwich (h : Bound B r) (A : Mat I) :
    ‖(A * A * B).trace‖ ≤ r * (A * Aᴴ).trace.re := by
  have e := sum_le_sum (s := univ) fun i _ => sandwich_bound h A i
  rw [← Finset.mul_sum,← Finset.mul_sum,sum_add_distrib,
    ← Complex.re_sum,← Complex.re_sum] at e
  have t : 2 * ‖(A*B*A).trace‖ ≤ r * ((A*Aᴴ).trace.re + (Aᴴ*A).trace.re) :=
    le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 2)) e
  rw [trace_mul_cycle, trace_mul_comm Aᴴ] at t
  linarith

def symmPart (A : Mat I) := (1/2 : ℝ) • A + (1/2 : ℝ) • Aᴴ

theorem exp_half (A : Mat I) :
    exp ((1/2 : ℝ) • A) * exp ((1/2 : ℝ) • A) = exp A := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, show
    (1/2 : ℝ) + 1/2 = 1 by norm_num, one_smul]

theorem insertion [Nonempty I] (h : Bound B r) (hr : 0 ≤ r) (A : Mat I) :
    ‖(exp A * B).trace‖ ≤ r * (exp (symmPart A)).trace.re := by
  rw [← exp_half A]
  refine (trace_sandwich h _).trans (mul_le_mul_of_nonneg_left ?_ hr)
  simpa only [conjTranspose_smul,star_trivial,symmPart] using split_exp ((1/2 : ℝ) • A)

theorem symmetric_insertion (h : Bound B r) (ha : A.IsHermitian) :
    ‖(exp A * B).trace‖ ≤ r * (exp A).trace.re := by
  have e := trace_sandwich h (exp ((1/2 : ℝ) • A))
  rwa [← Matrix.exp_conjTranspose,conjTranspose_smul,star_trivial,ha.eq,exp_half] at e

end Exciton
