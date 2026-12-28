module

public import Exciton.SunSize
public import Exciton.SunSigned

/-! Exact cold cosine weights, including the extra coordinate and the entropy of shift sizes. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Solis
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Topology Real
variable {R L h x y t a b c u v d δ : ℝ} {n m : ℕ}


def activity (R h : ℝ) (n m : ℕ) :=
  log (coeff R h n m/2) + (offset R h m / 8)^2/2

theorem pay (R h : ℝ) (hm : m ∈ core n) :
    exp (activity R h n m - (offset R h m / 8)^2/2) = coeff R h n m/2 := by
  rw [activity,add_sub_cancel_right,exp_log]
  exact half_pos (coeff_pos _ _ (core_iff.mp hm).2.le)

theorem Scale.price (q : Scale R h n d) (hm : m ∈ core n) :
    activity R h n m + log n ≤ -3*d/4-(offset R h m)^2/128 := by
  obtain ⟨hm₀,hm₁⟩ := core_iff.mp hm
  have hp : 0 < (n:ℝ) := by exact_mod_cast hm₀.trans hm₁
  have h₁ : log n ≤ d/4 := by
    rw [← exp_le_exp,exp_log hp]
    exact q.cap.trans q.large.2.2
  have h₂ : log (coeff R h n m/2) ≤ -d-(offset R h m)^2/64 := by
    rw [← exp_le_exp,exp_log (half_pos (coeff_pos _ _ hm₁.le))]
    exact (half_le_self (coeff_nn ..)).trans (q.fine.short hm₀ hm₁)
  unfold activity
  linarith

theorem Scale.cosine (q : Scale R h n d) (t : ℝ) :
    exp (-(R^2)*(1-cos t)) = exp (-correction R h n (R*t)) *
    (kernel (period R) (R*t) + ∑ m ∈ core n,
      exp (activity R h n m - (offset R h m / 8)^2/2) *
      pair (period R) (R*t) (offset R h m)) := by
  have he := q.fine.exact (R*t)
  rw [Solis.cost,density,mul_div_cancel_left₀ _ q.mesh.pos.ne',q.mesh.real_shifts,← neg_mul] at he
  rw [he]
  congr 2
  exact sum_congr rfl fun m hm => by rw [pay R h hm]

theorem Scale.curve_bound (q : Scale R h n d) (y : ℝ) :
    |deriv (deriv (correction R h n)) y| ≤ 8/d :=
  (q.fine.global y).2.trans q.cost

theorem ready (D : ℝ) : ∀ᶠ K : ℝ in atTop, ∃ (d : ℝ) (n : ℕ) (h : ℝ),
    D ≤ d ∧ Scale (√K) h n d := by
  filter_upwards [Real.tendsto_sqrt_atTop.eventually large_scale,
    Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop (D^8))] with K hk hr
  obtain ⟨d,n,h,q⟩ := hk
  refine ⟨d,n,h,?_,q⟩
  by_contra! ht
  exact (pow_lt_pow_left₀ ht q.dpos.le (by decide : 8 ≠ 0)).not_ge (hr.trans q.power.le)
end Exciton.Solis
