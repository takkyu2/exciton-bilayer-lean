module

public import Exciton.EchoDivide

/-! An entrywise finite-difference criterion and the effect of changing a whole set of real variables. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Knots

variable {I : Type} [DecidableEq I] {F : (I → ℝ) → ℝ} {K : I → I → ℝ}

def diff (F : (I → ℝ) → ℝ) (x u : I → ℝ) := F (x+u)-F x

def FlatBound (F : (I → ℝ) → ℝ) (K : I → I → ℝ) :=
  ∀ (x : I → ℝ) (i j : I) (u v : ℝ), |u| < 1/2 → |v| < 1/2 →
    |diff F (x+Pi.single j v) (Pi.single i u) - diff F x (Pi.single i u)| ≤
      K i j * |u| * |v|

omit [DecidableEq I] in
theorem diff_swap (F : (I → ℝ) → ℝ) (x u v : I → ℝ) :
    diff F (x+u) v - diff F x v = diff F (x+v) u - diff F x u := by
  simp only [diff,add_right_comm x u v]
  ring

theorem from_small {g : ℝ → ℝ} {c : ℝ}
    (h : ∀ t s, |s| < 1/2 → |g (t+s) - g t| ≤ c * |s|) (v : ℝ) :
    |g v - g 0| ≤ c * |v| := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*|v|)
  have hr : 0 < (n:ℝ) := by linarith [abs_nonneg v]
  let x := v/n
  have hx : |x| < 1/2 := by rw [show x = v/n from rfl, abs_div,abs_of_pos hr,div_lt_iff₀ hr]; linarith
  have he (k : ℕ) : |g (k*x) - g 0| ≤ k*(c*|x|) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_mul,one_mul]
      have hh := abs_sub_le (g (k*x+x)) (g (k*x)) (g 0)
      linarith [h (k*x) x hx]
  have hh := he n
  have ha : (n:ℝ)*x = v := mul_div_cancel₀ _ hr.ne'
  rw [ha] at hh
  refine hh.trans_eq ?_
  rw [mul_left_comm,← abs_of_pos hr,← abs_mul,ha]

theorem global_coordinate {g : (I → ℝ) → ℝ} {i : I} {c : ℝ}
    (h : ∀ (x : I → ℝ) (s : ℝ), |s| < 1/2 →
      |g (x+Pi.single i s) - g x| ≤ c * |s|) (x : I → ℝ) (v : ℝ) :
    |g (x+Pi.single i v)-g x| ≤ c*|v| := by
  have ht := from_small (g:=fun t => g (x+Pi.single i t)) (c:=c) (fun t s hs => by
    rw [Pi.single_add,← add_assoc]
    exact h _ _ hs) v
  simpa only [Pi.single_zero,add_zero] using ht

theorem FlatBound.all (h : FlatBound F K) (x : I → ℝ) (i j : I) (u v : ℝ) :
    |diff F (x+Pi.single j v) (Pi.single i u) - diff F x (Pi.single i u)| ≤
      K i j * |u| * |v| := by
  rw [diff_swap,mul_right_comm]
  refine global_coordinate (g:=fun x => diff F x (Pi.single j v)) ?_ x u
  intro t s hs
  rw [diff_swap,mul_right_comm]
  exact global_coordinate (g:=fun x => diff F x (Pi.single i s))
    (fun x w hw => h x i j s w hs hw) t v

end Knots

end Exciton
