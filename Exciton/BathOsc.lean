module

public import Exciton.BathSite

/-! Sharp coordinate oscillations and the local covariance pairing. -/

@[expose] public section
noncomputable section
open Finset Function
namespace Exciton.Bath
set_option backward.isDefEq.respectTransparency false

variable {I T : Type} [DecidableEq I] [Fintype T] [Nonempty T]
    {p f g : (I → T) → ℝ} {i j : I} {x y : I → T} {a b : T} {d : ℝ}


variable [Fintype I]

def osc (f : (I → T) → ℝ) (i : I) :=
  univ.sup' univ_nonempty (fun z : (I → T) × T => |f z.1 - f (update z.1 i z.2)|)

theorem osc_max (f : (I → T) → ℝ) (i : I) :
    ∃ (x : I → T) (a : T), osc f i = |f x - f (update x i a)| := by
  obtain ⟨⟨x,a⟩,_,he⟩ := exists_mem_eq_sup' univ_nonempty
    (fun z : (I → T) × T => |f z.1 - f (update z.1 i z.2)|)
  exact ⟨x,a,he⟩

theorem osc_le (h : ∀ (x : I → T) a, |f x - f (update x i a)| ≤ d) : osc f i ≤ d := by
  obtain ⟨x,a,he⟩ := osc_max f i
  exact he.le.trans (h x a)

theorem osc_nn (f : (I → T) → ℝ) (i : I) : 0 ≤ osc f i := by
  obtain ⟨x,a,he⟩ := osc_max f i
  rw [he]
  exact abs_nonneg _

theorem le_osc (f : (I → T) → ℝ) (i : I) (x : I → T) (a : T) :
    |f x - f (update x i a)| ≤ osc f i :=
  le_sup' (f:=fun z : (I → T) × T => |f z.1 - f (update z.1 i z.2)|) (mem_univ (x,a))

theorem Law.resample_bound (h : Law p) (f : (I → T) → ℝ) (i : I) (x : I → T) :
    |f x - resample p i f x| ≤ osc f i := by
  calc
    _ = |∑ a, prob p i x a * (f x - f (update x i a))| := by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,prob_sum h.pos,one_mul,resample]
    _ ≤ ∑ a, prob p i x a * osc f i := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
      rw [abs_mul,abs_of_pos (prob_pos h.pos i x a)]
      exact mul_le_mul_of_nonneg_left (le_osc ..) (prob_pos h.pos ..).le
    _ = _ := by rw [← sum_mul,prob_sum h.pos,one_mul]

theorem Law.off (h : Law p) (i : I) (f g : (I → T) → ℝ) :
    avg p (fun x => (f x - resample p i f x) * resample p i g x) = 0 := by
  rw [← stationary h i]
  have he (x : I → T) :
      resample p i (fun y => (f y - resample p i f y) * resample p i g y) x = 0 := by
    rw [resample]
    simp only [resample_fixed,← mul_assoc,← sum_mul,mul_sub,sum_sub_distrib,
      prob_sum h.pos,one_mul]
    rw [show (∑ a, prob p i x a * f (update x i a)) = resample p i f x by rfl,
      sub_self,zero_mul]
  simp only [avg,he,mul_zero,sum_const_zero]

theorem Law.pair (h : Law p) (i : I) (f g : (I → T) → ℝ) :
    |avg p (fun x => (f x - resample p i f x) * g x)| ≤ osc f i * osc g i := by
  rw [← sub_zero (avg p _),← h.off i f g,avg,avg,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (g:=fun x => p x * (osc f i * osc g i)) fun x _ => ?_).trans ?_)
  · rw [← mul_sub,← mul_sub,abs_mul,abs_of_pos (h.pos x),abs_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (h.resample_bound f i x) (h.resample_bound g i x)
        (abs_nonneg _) (osc_nn ..)) (h.pos x).le
  rw [← sum_mul,h.norm,one_mul]

end Exciton.Bath
