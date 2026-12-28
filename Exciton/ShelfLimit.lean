module

public import Exciton.ShelfLog

/-! Pass local changes and translated costs through the whole finite volume. -/

@[expose] public section
noncomputable section
open Finset Filter Topology
namespace Exciton.Knots
set_option backward.isDefEq.respectTransparency false

open Expansion Census
variable {I V : Type} [DecidableEq I]

variable [Fintype I] {ε : ℝ}

theorem all_sites {D : (I → ℝ) → ℝ}
    (h : ∀ (i : I) (t v : I → ℝ), (∀ x, x ≠ i → t x = v x) → |D v-D t| ≤ ε)
    (v t : I → ℝ) : |D v-D t| ≤ Fintype.card I * ε := by
  obtain ⟨A,ha⟩ := restore_order (univ : Finset I)
  let T (S : Finset I) (i : I) := if i ∈ S then v i else t i
  have hv : T univ = v := by ext; simp [T]
  have ht : T ∅ = t := by ext; simp [T]
  specialize ha (D ∘ T)
  simp only [Function.comp_apply,hv,ht] at ha
  rw [← ha,← nsmul_eq_mul,← card_univ,← sum_const]
  apply (abs_sum_le_sum_abs ..).trans
  exact sum_le_sum fun i _ => h i _ _ (fun x hx => by simp [T,hx])

omit [DecidableEq I] in
theorem approach_sum {F : ℕ → I → ℝ} {H : ℕ → I → ℝ} {y : ℝ}
    (hf : Tendsto (fun n => ∑ i, F n i) atTop (𝓝 y))
    (hh : ∀ i, ∀ᶠ n in atTop, |F n i-H n i| ≤ ε)
    (r : ℝ) (hr : 0 < r) :
    ∀ᶠ n in atTop, |y-∑ i, H n i| ≤ Fintype.card I*ε+r := by
  filter_upwards [Metric.tendsto_nhds.mp hf r hr,(eventually_all_finset univ).mpr
    (fun i _ => hh i)] with n hn hn'
  rw [Real.dist_eq,abs_sub_comm] at hn
  rw [add_comm]
  apply (abs_sub_le _ (∑ i, F n i) _).trans
  apply add_le_add hn.le
  rw [← sum_sub_distrib,← nsmul_eq_mul,← card_univ,← sum_const]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum hn')

end Exciton.Knots
