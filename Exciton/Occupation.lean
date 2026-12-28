module

public import Exciton.Summability
public import Exciton.GroundResponse

/-! A volume independent bound on every natural exciton occupation. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus

variable {X : Type} [Fintype X] {W : Mat X} {μ : ℂ} {v : X → ℂ} {M : ℝ}

theorem mode_bound (hw : ∀ x, ∑ y, ‖W x y‖ ≤ M)
    (hv : v ≠ 0) (he : W *ᵥ v = μ • v) : ‖μ‖ ≤ M := by
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hv
  obtain ⟨x,_,hx⟩ := exists_max_image univ (fun i => ‖v i‖) ⟨z,mem_univ _⟩
  have hp : 0 < ‖v x‖ := (norm_pos_iff.mpr hz).trans_le (hx z (mem_univ _))
  apply le_of_mul_le_mul_right _ hp
  rw [← norm_mul,show μ * v x = (μ • v) x from rfl,← he,mulVec,dotProduct]
  refine (norm_sum_le ..).trans ?_
  simp_rw [norm_mul]
  exact (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hx y (mem_univ y))
    (norm_nonneg _)).trans (by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (hw x) hp.le)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p q : ℕ} [NeZero q]
    {N : ι → ℕ} [∀ i, NeZero (N i)] {h U β : ℝ}
open Plateau Cold

theorem insulator_modes (a : ι) (hp : 0 < p) (hpq : p < q) (ha : 2*p ≠ q)
    (hL : ∀ i, 3 ≤ N i) (hi : Fintype.card ι ≤ 3)
    (hh : 0 ≤ h) (hh' : h ≤ cutoff q) (hu : |U| ≤ scale) (hb : 0 ≤ β) :
    let W := Matrix.of (G (array a p q N h) (filling p N) U β 0)
    (∀ x, ∑ y, ‖W x y‖ ≤ 27648 * (q:ℝ)) ∧
      ∀ μ : ℂ, ∀ v, v ≠ 0 → W *ᵥ v = μ • v → ‖μ‖ ≤ 27648 * (q:ℝ) := by
  intro W
  suffices hw : ∀ x, ∑ y, ‖W x y‖ ≤ 27648 * (q:ℝ) from
    ⟨hw,fun _ _ => mode_bound hw⟩
  intro x
  refine (geometric_cells (P := period a q) (N := N) (F := W x) (C := 512)
    (by norm_num) x (cluster_all a hp hpq ha hL hi hh hh' hu hb x)).trans ?_
  rw [period_prod]
  push_cast
  have ht := pow_le_pow_right₀ (by norm_num : 1 ≤ (3:ℝ)) hi
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 512 * (2 * (q:ℝ)))).trans_eq ?_
  ring

end Torus

end Exciton
