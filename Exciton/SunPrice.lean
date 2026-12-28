module

public import Exciton.SunScalar

/-! Uniform norm bounds for the values and the first two derivatives throughout an open half-line. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Solis
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Topology Real
variable {R L h x y t a b c u v d δ : ℝ} {n m : ℕ}


def tax (R d : ℝ) := exp (-d) * 9 * (18+4*(period R)^2)
def major (R d : ℝ) (k : ℕ) := tax R d * (1/2:ℝ)^k

theorem tax_pos (R d : ℝ) : 0 < tax R d := by unfold tax; positivity

theorem has_major (R d : ℝ) : HasSum (major R d) (2*tax R d) := by
  have ht := (hasSum_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)).mul_left
    (tax R d)
  norm_num at ht
  rw [mul_comm]
  exact ht

theorem Fine.coef_gauss (q : Fine R h n d x) (hm : 0 < m) (hm' : m ≤ n) (k : ℕ) :
    coeff R h n m * exp (-(tailArg R h m k ^ 2)/8) ≤ exp (-d) := by
  rcases hm'.eq_or_lt with rfl|he
  · rw [q.coeff_top,one_mul,exp_le_exp]
    have hp : 8*d ≤ tailArg R h m k := by
      rw [tailArg,q.length]
      exact q.long.trans (le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg _) (period_pos q.pos).le))
    linarith only [hp,q.large,sq_nonneg (tailArg R h m k - 1)]
  exact (mul_le_of_le_one_right (coeff_nn ..)
    (exp_le_one_iff.mpr (by linarith only [sq_nonneg (tailArg R h m k)]))).trans (q.light hm he)

theorem Fine.price (q : Fine R h n d x) (hm : 0 < m) (hm' : m ≤ n) (k : ℕ)
    (hy : -1 ≤ y) :
    part R h n m k y * (2*tailArg R h m k ^ 2 + 4*period R^2 + 2) ≤ major R d k := by
  let s := tailArg R h m k
  have hs : 8*(k:ℝ) ≤ s := by
    dsimp [s,tailArg]
    have hh := q.step
    rw [mul_comm (8:ℝ)]
    exact (mul_le_mul_of_nonneg_left (by linarith only [q.long,q.large] : 8 ≤ period R)
      (Nat.cast_nonneg k)).trans (le_add_of_nonneg_left (by positivity))
  have hu := scalar_decay ((by positivity : (0:ℝ) ≤ 8*(k:ℝ)).trans hs) hs hy (q.score_pos y)
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (coeff_nn R h n m)) (by positivity)).trans ?_
  have ht := mul_le_mul_of_nonneg_right (q.coef_gauss hm hm' k)
    (by positivity : 0 ≤ 9*((1/2:ℝ)^k))
  have hp := mul_le_mul ht (scalar_price s (period R)) (by positivity) (by positivity)
  unfold major tax
  dsimp [s] at *
  convert hp using 1 <;> ring

theorem Fine.control (q : Fine R h n d x) (hm : 0 < m) (hm' : m ≤ n) (k : ℕ)
    (hy : -1 ≤ y) :
    ‖part R h n m k y‖ ≤ major R d k ∧
    ‖partD R h n m k y‖ ≤ major R d k ∧ ‖partH R h n m k y‖ ≤ major R d k := by
  have hb := q.bend y
  have ht := mul_le_of_le_one_right (period_pos q.pos).le q.tiny
  obtain ⟨h₀,h₁,h₂⟩ := scalar_three (q.speed y).1 (q.speed y).2 hb.1 (hb.2.trans ht)
    (tailArg R h m k)
  have hp := part_pos R h n m k y
  have hc := q.price hm hm' k hy
  simp only [partD,partH,Real.norm_eq_abs,abs_mul,abs_of_nonneg hp]
  exact ⟨(le_mul_of_one_le_right hp h₀).trans hc,
    (mul_le_mul_of_nonneg_left h₁ hp).trans hc,(mul_le_mul_of_nonneg_left h₂ hp).trans hc⟩

end Exciton.Solis
