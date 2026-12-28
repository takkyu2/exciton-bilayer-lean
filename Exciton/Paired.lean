module

public import Exciton.Carve
public import Exciton.Contrast

/-! Exponential summability of the cross terms in a midpoint fluctuation test. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

variable {I : Type} [Fintype I] [DecidableEq I]
    {K A B P : Op I} {β t r α M : ℝ} {u v : I}

theorem contrast_cost (K : Op I) (u : I) (ht : 0 ≤ t) :
    Cost K t (contrast (exp (t • K)) u) 8 := by
  have hc (p q : Bool) : Cost K t (bit u p * exp (t • K) * bit u q) 4 := by
    simpa only [add_zero,zero_add,mul_one,show (2:ℝ)*2=4 by norm_num] using ((Cost.bit u p).mul (Cost.delay K ht)).mul (Cost.bit u q)
  exact ((hc true false).sub (hc false true)).mono (by norm_num)

theorem cross_cost (K : Op I) (u v : I) (hb : 0 ≤ β) :
    Cost K β (contrast (exp ((β/2) • K)) u * contrast (exp ((β/2) • K)) v) 64 := by
  have h := (contrast_cost K u (div_nonneg hb (by norm_num : (0:ℝ) ≤ 2))).mul (contrast_cost K v (div_nonneg hb (by norm_num : (0:ℝ) ≤ 2)))
  rwa [add_halves,show (8:ℝ)*8 = 64 by norm_num] at h

variable {E : Type}

theorem contrast_diff {f : ℂ → Op I} (hf : Differentiable ℂ f) (u : I) :
    Differentiable ℂ (fun w => contrast (f w) u) := by
  unfold contrast
  fun_prop

section
open Orbital Weak
variable {X : Type} [Fintype X] [DecidableEq X] {d : Pairing X}
    {g : Net X E} {Ω : Finset E} {u v : Mode X}
    {z : Source} {U : ℝ} {A B : E → ℝ} {w : ℂ} {f : X → ℕ}

theorem Layers.cross (hf : Layers d g Ω f) (hx : f u.1 = 0) (v : Mode X)
    (hs : Small g Ω U) (ha : Within Ω A B w 1) (hb : 2000 ≤ β) (hz : Strip β z) :
    let W := kernel d g Ω U A B w β z 1
    let P := exp ((β/2) • W)
    ‖(contrast P u * contrast P v).trace‖ ≤ ‖partition W β‖ * (64 / 4^(f v.1)) := by
  let H := hs.family ha hb hz d
  let P := fun l => exp ((β/2) • kernel d g Ω U A B w β z l)
  refine H.cut (F := fun l => (contrast (P l) u * contrast (P l) v).trace)
    (a := cutAt g f) ?_ ?_ ?_
  · intro m hm
    have ht := H.analytic.heat (β/2) m hm
    have h := (Expansion.diff_trace (J := Space X)).comp
      ((contrast_diff ht u).mul (contrast_diff ht v))
    exact h
  · intro l hl
    exact (cross_cost _ u v (by linarith : 0 ≤ β)).trace (H.bounds l hl).2
  intro k hk l _ he
  exact (hf.split he U β A B w z).contrast_zero
    (u := u) (v := v) (by omega) hk.not_ge _

end

end Exciton.Cold
