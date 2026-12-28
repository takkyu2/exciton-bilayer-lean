module

public import Exciton.ShelfGate

/-! An almost constant difference is small whenever it is an approximate sum of bounded translations. -/

@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Exciton.Knots
set_option backward.isDefEq.respectTransparency false

open Expansion Census
variable {I V : Type} [DecidableEq I]

variable [AddCommGroup V] [Fintype I] {C ε δ : ℝ} {s : I → V}
    {G : ℕ → I → V → ℝ} {D : V → ℝ}

theorem small_difference (hb : ∀ i t, ∀ᶠ n in atTop, |G n i t| ≤ C)
    (h : ∀ t, ∀ r : ℝ, 0 < r → ∀ᶠ n in atTop,
      |D t - ∑ i, (G n i (t+s i)-G n i t)| ≤ ε+r)
    (hc : ∀ x y, |D x-D y| ≤ δ) (x : V) : |D x| ≤ δ+ε := by
  apply le_of_forall_pos_le_add
  intro r hr
  let b : ℝ := if 0 ≤ D x then 1 else -1
  have hu : |b| = 1 := by unfold b; split <;> simp
  have he : b * D x = |D x| := by
    unfold b
    split
    next ha => rw [abs_of_nonneg ha,one_mul]
    next ha => rw [abs_of_neg (lt_of_not_ge ha),neg_one_mul]
  let H n i v := b * G n i v
  have hh (i) (_ : i ∈ (univ : Finset I)) (v) : ∀ᶠ n in atTop, |H n i v| ≤ C := by
    filter_upwards [hb i v] with n hn
    simpa only [H,abs_mul,hu,one_mul] using hn
  have hk : |D x|-(δ+ε+r) ≤ 0 := by
    apply bounded_orbit (s:=s) hh
    intro t
    filter_upwards [h t r hr] with n hn
    simp only [H,← mul_sub,← mul_sum]
    have ha := abs_sub_le (D x) (D t) (∑ i, (G n i (t+s i)-G n i t))
    have hm := abs_le.mp (show |b*(D x - ∑ i, (G n i (t+s i)-G n i t))| ≤ δ+(ε+r) by
      rw [abs_mul,hu,one_mul]
      exact ha.trans (add_le_add (hc x t) hn))
    rw [mul_sub,he] at hm
    linarith
  linarith

end Exciton.Knots
