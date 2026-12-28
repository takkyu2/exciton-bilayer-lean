module

public import Exciton.VortBridge

/-! Linear combination of real edge fields and its quadratic cost. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

variable {a k : ι} {q : Faces N} {b b' : ι → Point N → ℝ} {w : ℕ}


abbrev Edges (N : ι → ℕ) := ι → Point N → ℝ

variable {I : Type}

omit [Fintype ι] [DecidableEq ι] [∀ k, NeZero (N k)] in
theorem edges_apply (S : Finset I) (b : I → Edges N) (i : ι) (x : Point N) :
    (∑ k ∈ S, b k) i x = ∑ k ∈ S, b k i x := by
  simp [Finset.sum_apply]

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem rcurl_sum (S : Finset I) (b : I → Edges N) (x : Point N) (i j : ι) :
    rcurl (∑ k ∈ S, b k) x i j = ∑ k ∈ S, rcurl (b k) x i j := by
  simp only [rcurl,fd,edges_apply,sum_sub_distrib]

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem rcurl_smul (c : ℝ) (b : Edges N) (x : Point N) (i j : ι) :
    rcurl (c • b) x i j = c * rcurl b x i j := by
  simp only [rcurl,fd,Pi.smul_apply,smul_eq_mul,mul_sub]

theorem cost_sum (S : Finset I) (b : I → Edges N) :
    cost (∑ k ∈ S, b k) univ ≤ S.card * ∑ k ∈ S, cost (b k) univ := by
  unfold cost strength
  rw [sum_comm (s:=S),mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [sum_comm (s:=S),mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun k => b k i x)
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,edges_apply] using h

theorem cost_sum_le (S : Finset I) (b : I → Edges N) {C : ℝ}
    (h : ∀ k ∈ S, cost (b k) univ ≤ C) :
    cost (∑ k ∈ S, b k) univ ≤ (S.card:ℝ)^2*C := by
  rw [sq,mul_assoc]
  refine (cost_sum S b).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact (sum_le_sum h).trans (by simp)

theorem cost_smul (c : ℝ) (b : Edges N) :
    cost (c • b) univ = c^2 * cost b univ := by
  simp only [cost,strength,Pi.smul_apply,smul_eq_mul,mul_pow,mul_sum]

omit [Fintype ι] [DecidableEq ι] [∀ k, NeZero (N k)] in
theorem boxed_sum (S : Finset I) (b : I → Edges N)
    (h : ∀ k ∈ S, ∀ i, boxed o r (b k i)) (i : ι) : boxed o r ((∑ k ∈ S, b k) i) := by
  intro x j hx
  simp only [edges_apply]
  exact sum_eq_zero fun k hk => h k hk i x j hx

end Exciton.Boreas.Vortex
