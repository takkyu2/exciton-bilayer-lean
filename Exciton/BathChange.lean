module

public import Exciton.BathOdds
public import Exciton.BathOsc

/-! Effect of one-site resampling on every other coordinate oscillation. -/

@[expose] public section
noncomputable section
open Finset Function
namespace Exciton.Bath
set_option backward.isDefEq.respectTransparency false

variable {I T : Type} [DecidableEq I] [Fintype T] [Nonempty T]
    {p f g : (I → T) → ℝ} {i j : I} {x y : I → T} {a b : T} {d : ℝ}


variable [Fintype I]

theorem Breaks.swap (h : Breaks p i x y d) (hl : Law p) (f : (I → T) → ℝ) :
    |(∑ a, (prob p i x a - prob p i y a) * f (update y i a))| ≤ 2*d * osc f i := by
  have hz : (∑ a, (prob p i x a - prob p i y a) * f y) = 0 := by
    rw [← sum_mul,sum_sub_distrib,prob_sum hl.pos,prob_sum hl.pos,sub_self,zero_mul]
  rw [← sub_zero (∑ a, _),← hz,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (g:=fun a => |prob p i x a-prob p i y a| * osc f i) fun a _ => ?_).trans ?_)
  · rw [← mul_sub,abs_mul,abs_sub_comm (f _)]
    exact mul_le_mul_of_nonneg_left (le_osc ..) (abs_nonneg _)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (h.total hl.pos) (osc_nn ..)

theorem Breaks.effect (h : Breaks p i x (update x j b) d)
    (hl : Law p) (hij : i ≠ j) (f : (I → T) → ℝ) :
    |resample p i f x - resample p i f (update x j b)| ≤ osc f j + 2*d * osc f i := by
  let y := update x j b
  have he : resample p i f x - resample p i f y =
      (∑ a, prob p i x a * (f (update x i a) - f (update y i a))) +
      (∑ a, (prob p i x a-prob p i y a) * f (update y i a)) := by
    rw [resample,resample,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun a _ => by ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ (h.swap hl f))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (g:=fun a => prob p i x a * osc f j) fun a _ => ?_).trans ?_)
  · rw [abs_mul,abs_of_pos (prob_pos hl.pos ..)]
    dsimp [y]
    rw [update_comm hij.symm]
    exact mul_le_mul_of_nonneg_left (le_osc ..) (prob_pos hl.pos ..).le
  rw [← sum_mul,prob_sum hl.pos,one_mul]

structure Influence (p : (I → T) → ℝ) (C : I → I → ℝ) : Prop extends Law p where
  nn : ∀ i j, 0 ≤ C j i
  diff : ∀ i j, i ≠ j → ∀ x b, Breaks p i x (update x j b) (C j i / 2)

variable {C : I → I → ℝ}

theorem Influence.cost (hc : Influence p C) (i j : I) (f : (I → T) → ℝ)
    (x : I → T) (b : T) :
    |resample p i f x - resample p i f (update x j b)| ≤
      (osc f j - (if i = j then osc f j else 0)) + C j i * osc f i := by
  split
  · subst i
    rw [resample_fixed,sub_self,abs_zero,sub_self,zero_add]
    exact mul_nonneg (hc.nn ..) (osc_nn ..)
  next hij =>
    rw [sub_zero]
    simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using
      (hc.diff i j hij x b).effect hc.toLaw hij f

end Exciton.Bath
