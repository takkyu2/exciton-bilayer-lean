module

public import Exciton.FragmentBound

/-! Buying an enlarged support with a strictly positive allowance per mark. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Fragments

open Census
variable {I E K : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    [Fintype K] [DecidableEq K] {G : I → Finset I} {A B C : Finset I}
    {f : Finset K → Finset I} {P Q : Finset K} {S T : Finset E}
    {N : I → Finset E} {a : I → E → ℂ} {w : E → ℂ}
    {g : Finset K → Finset E → ℂ} {D : Finset E → I → ℂ} {b : I → ℂ}
    {F : Finset I → Finset E → ℂ}

def threshold (l k : ℕ) (x y : ℝ) := rebate l / (max 1 (x/y))^k

theorem threshold_pos (l k : ℕ) (x y : ℝ) : 0 < threshold l k x y :=
  div_pos (rebate_pos l) (by positivity)

theorem purchase {l k n m : ℕ} {x y ε : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (he : 0 ≤ ε) (ht : ε ≤ threshold l k x y) (hn : m ≤ k*n) :
    ε^n * x^m ≤ rebate l ^ n * y^m := by
  let t := max 1 (x/y)
  have hp : 1 ≤ t := le_max_left _ _
  have hx' : x ≤ t*y := (div_le_iff₀ hy).mp (le_max_right _ _)
  have hm := pow_le_pow_right₀ hp hn
  have ha : ε*t^k ≤ rebate l := (le_div_iff₀ (pow_pos (zero_lt_one.trans_le hp) _)).mp ht
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hx' m) (pow_nonneg he n)).trans ?_
  rw [mul_pow,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hy.le _)
  refine (mul_le_mul_of_nonneg_left hm (pow_nonneg he n)).trans ?_
  rw [pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg he (pow_nonneg (zero_le_one.trans hp) _)) ha _

end Fragments

end Exciton
