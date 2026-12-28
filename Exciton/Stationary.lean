module

public import Exciton.LocalCharge

/-! The Ward identity controls motion at the two ends of a bilinear. The number of sites meeting its first commutator is the only combinatorial cost. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Spread

open Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {K A B : Mat I} {P : J → Mat I} {U β r a b C : ℝ}
variable {W : Finset J} {u v : ℝ}

def touches (P : J → Mat I) (A B : Mat I) (W : Finset J) :=
  ∀ j ∉ W, P j * A = A * P j ∧ P j * B = B * P j

theorem stationary (K : Mat I) {P : J → Mat I} (U : ℝ) (hb : 0 < β)
    (ht : touches P A B W) :
    let R := state K P U β
    mixed R (bracket K A) B + mixed R A (bracket K B) +
      U * ∑ i ∈ W, (mixed R (P i * A) (P i * B) - mixed R (A * P i) (B * P i)) = 0 := by
  classical
  let H := scatter K P U
  let R := state K P U β
  have hz : (R * bracket H (cross A B)).trace = 0 := by
    have he := trace_bracket (cross A B) (β • H)
    rw [bracket_real,Matrix.mul_smul,trace_smul,smul_eq_zero] at he
    rw [show bracket H (cross A B) = -bracket (cross A B) H from (neg_sub ..).symm,
      Matrix.mul_neg,trace_neg,neg_eq_zero]
    exact he.resolve_left hb.ne'
  rw [show H = scatter K P U from rfl,commutator] at hz
  rw [← sum_subset (subset_univ W) (fun i _ hi => by
    rw [(ht i hi).1,(ht i hi).2,sub_self])] at hz
  have he := congrArg (fun z : ℂ => z.re / R.trace.re) hz
  simp only [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_sum,Matrix.mul_sub,
    trace_add,trace_smul,trace_sum,trace_sub,Complex.add_re,Complex.smul_re,Complex.re_sum,
    Complex.sub_re,Complex.zero_re,smul_eq_mul,zero_div,add_div,mul_div_assoc,sum_div,sub_div] at he
  exact he

def oneCost (r U C : ℝ) := charge r U C C + 1
def bracketCost (r U C : ℝ) (n : ℕ) := C + U * n * (2 * oneCost r U C * C)

variable [Nonempty I]

omit [Nonempty I] in
theorem Regular.cost (h : Regular K P U β r C) : 1 ≤ oneCost r U C :=
  le_add_of_nonneg_left (charge_pos h.start h.repulsion _ _).le

omit [Nonempty I] in
theorem Regular.nonneg (h : Regular K P U β r C) (n : ℕ) : 0 ≤ bracketCost r U C n :=
  add_nonneg h.norm_pos (mul_nonneg (mul_nonneg h.repulsion.le (Nat.cast_nonneg _))
    (mul_nonneg (mul_nonneg (by norm_num) (zero_le_one.trans h.cost)) h.norm_pos))

theorem Regular.pair_bound (h : Regular K P U β r C) (hb : Bound B C)
    (hv : 0 ≤ v) (ha : score (state K P U β) A ≤ v^2) :
    |mixed (state K P U β) A B| ≤ v*C := by
  apply le_of_sq_le_sq _ (mul_nonneg hv h.norm_pos)
  rw [sq_abs,mul_pow]
  exact (h.pos.schwarz h.weight A B).trans
    (mul_le_mul ha (h.up hb h.norm_pos) (h.pos.score_nonneg h.weight _) (sq_nonneg _))

omit [Nonempty I] in
theorem Regular.attach_bound (h : Regular K P U β r C)
    (ha : score (state K P U β) A ^2 ≤ charge r U C C * v^4) :
    score (state K P U β) A ≤ (oneCost r U C * v)^2 := by
  have h₁ : charge r U C C ≤ oneCost r U C := le_add_of_nonneg_right zero_le_one
  have h₂ : 0 ≤ oneCost r U C := zero_le_one.trans h.cost
  have h₃ : charge r U C C ≤ oneCost r U C ^ 4 :=
    h₁.trans (le_self_pow₀ h.cost (by decide))
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [← pow_mul,show 2*2 = 4 by decide,mul_pow]
  exact ha.trans (mul_le_mul_of_nonneg_right h₃ (by positivity))

theorem Regular.motion (h : Regular K P U β r C) (ha : Bound A C)
    (hd : Bound (bracket K A) C) (hd' : Bound (bracket K (bracket K A)) C)
    (ht : touches P A (bracket K A) W) {n : ℕ} (hn : W.card ≤ n)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hs : score (state K P U β) A ≤ v^4) :
    score (state K P U β) (bracket K A) ≤ bracketCost r U C n * v := by
  let R := state K P U β
  let D := bracket K A
  let f (i : J) := mixed R (P i*A) (P i*D) - mixed R (A*P i) (D*P i)
  have h₁ : |mixed R A (bracket K D)| ≤ v*C :=
    h.pair_bound hd' hv (hs.trans (pow_le_pow_of_le_one hv hv' (by decide)))
  have h₂ : 0 ≤ oneCost r U C := zero_le_one.trans h.cost
  have hc := charge_pos h.start h.repulsion C C
  have hi (i : J) : |f i| ≤ 2 * (oneCost r U C * v * C) := by
    have hc' := mul_le_mul_of_nonneg_left hs hc.le
    have hx := h.attach_bound ((h.left ha h.norm_pos i).trans hc')
    have hy := h.attach_bound ((h.right ha h.norm_pos i).trans hc')
    have he₁ : Bound (P i * D) C := by simpa using (h.norm i).mul hd
    have he₂ : Bound (D * P i) C := by simpa using hd.mul (h.norm i)
    rw [two_mul]
    exact (abs_sub ..).trans (add_le_add (h.pair_bound he₁ (mul_nonneg h₂ hv) hx)
      (h.pair_bound he₂ (mul_nonneg h₂ hv) hy))
  have hj : |∑ i ∈ W, f i| ≤ n * (2 * (oneCost r U C * v * C)) := by
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (s := W) fun i _ => hi i).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn)
      (by have := h.norm_pos; positivity)
  have he : score R D + mixed R A (bracket K D) + U * ∑ i ∈ W, f i = 0 :=
    stationary K U (h.start.trans_le h.cold) ht
  change score R D ≤ _
  unfold bracketCost
  linarith [(abs_le.mp h₁).1,mul_le_mul_of_nonneg_left (abs_le.mp hj).1 h.repulsion.le]


end Spread

end Exciton
