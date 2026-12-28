module

public import Exciton.KnotStable

/-! A scalar estimate in the deletion recurrence. The factor two in the price pays for one more layer. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Knots

open Expansion Census
variable {I : Type} [DecidableEq I] {J K S T : Finset I} {i : I}
    {G : I → Finset I} {W : Finset I → ℂ} {ε : ℝ} {D : ℕ}

open Filter Topology
variable [Fintype I] {Y Y' : ℕ → Finset I → ℂ} {z w : ℂ}

variable {W' : Finset I → ℂ} {k : ℕ} {R : ℕ → I → Prop}

def fade (k : ℕ) := 2 * (1/16:ℝ)^k

theorem fade_nonneg (k : ℕ) : 0 ≤ fade k := by unfold fade; positivity

theorem attenuate {x y c d a b u v : ℂ} {p r : ℝ}
    (hp : 0 ≤ p) (hs : r ≤ 1/256)
    (hc : x*(1+c) = a+u) (hd : y*(1+d) = b+v)
    (hl : ‖c‖ ≤ r) (hy : ‖y‖ ≤ p*2)
    (ha : ‖a-b‖ ≤ fade (k+1)*p) (hu : ‖u-v‖ ≤ fade k*(p*r))
    (ht : ‖c-d‖ ≤ fade k*r) : ‖x-y‖ ≤ fade (k+1)*(p*2) := by
  have h₀ : 3/4 ≤ ‖1+c‖ := by
    have hh := norm_sub_norm_le (1:ℂ) (-c)
    rw [sub_neg_eq_add,norm_one,norm_neg] at hh
    linarith
  have he : (x-y)*(1+c) = (a-b)+(u-v)-y*(c-d) := by
    linear_combination hc - hd
  have hf : ‖x-y‖ * ‖1+c‖ ≤ fade (k+1)*p + fade k*(p*r) + p*2*(fade k*r) := by
    rw [← norm_mul,he]
    exact (norm_sub_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add ha hu))
      (by rw [norm_mul]; exact mul_le_mul hy ht (norm_nonneg _) (by positivity)))
  have h := mul_le_mul_of_nonneg_left hs (mul_nonneg (fade_nonneg k) hp)
  have hh := mul_nonneg (fade_nonneg k) hp
  have hk : fade (k+1) = fade k / 16 := by unfold fade; rw [pow_succ]; ring
  rw [hk] at hf ⊢
  linarith [mul_le_mul_of_nonneg_left h₀ (norm_nonneg (x-y))]

end Knots

end Exciton
