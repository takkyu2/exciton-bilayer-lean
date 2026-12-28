module

public import Exciton.BathSite

/-! From mixed increments of the log weight to a conditional probability bound. -/

@[expose] public section
noncomputable section
open Finset Function
namespace Exciton.Bath
set_option backward.isDefEq.respectTransparency false

variable {I T : Type} [DecidableEq I] [Fintype T] [Nonempty T]
    {p f g : (I → T) → ℝ} {i j : I} {x y : I → T} {a b : T} {d : ℝ}


theorem log_pays {u v d : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : Real.log u - Real.log v ≤ d) : u - v ≤ d * u := by
  have ht := Real.log_le_sub_one_of_pos (div_pos hv hu)
  rw [Real.log_div hv.ne' hu.ne'] at ht
  have hk : 1 - d ≤ v / u := by linarith
  linarith only [(le_div_iff₀ hu).mp hk]

theorem log_cost {u v d : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : |Real.log u - Real.log v| ≤ d) : |u - v| ≤ d * (u + v) := by
  have hd := (abs_nonneg _).trans h
  apply abs_le.mpr
  constructor
  · have hh := log_pays hv hu (by linarith only [(abs_le.mp h).1] :
      Real.log v - Real.log u ≤ d)
    linarith only [hh,mul_nonneg hd hu.le]
  have hh := log_pays hu hv (abs_le.mp h).2
  linarith only [hh,mul_nonneg hd hv.le]

def Breaks (p : (I → T) → ℝ) (i : I) (x y : I → T) (d : ℝ) :=
  ∀ a b, |Real.log (p (update x i a)) + Real.log (p (update y i b)) -
    (Real.log (p (update x i b)) + Real.log (p (update y i a)))| ≤ d

theorem Breaks.each (h : Breaks p i x y d) (hp : ∀ z, 0 < p z) (a : T) :
    |prob p i x a - prob p i y a| ≤ d * (prob p i x a + prob p i y a) := by
  have hx := mass_pos hp i x
  have hy := mass_pos hp i y
  rw [prob,prob,div_sub_div _ _ hx.ne' hy.ne',div_add_div _ _ hx.ne' hy.ne',abs_div,
    abs_of_pos (mul_pos hx hy),← mul_div_assoc,div_le_div_iff_of_pos_right (mul_pos hx hy)]
  unfold mass
  rw [mul_sum,sum_mul,← sum_sub_distrib,← sum_add_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
  apply log_cost (mul_pos (hp _) (hp _)) (mul_pos (hp _) (hp _))
  rw [Real.log_mul (hp _).ne' (hp _).ne',Real.log_mul (hp _).ne' (hp _).ne']
  exact h a b

theorem Breaks.total (h : Breaks p i x y d) (hp : ∀ z, 0 < p z) :
    (∑ a, |prob p i x a - prob p i y a|) ≤ 2 * d := by
  refine (sum_le_sum (fun a _ => h.each hp a)).trans ?_
  rw [← mul_sum,sum_add_distrib,prob_sum hp,prob_sum hp]
  exact le_of_eq (by ring)

end Exciton.Bath
