module

public import Exciton.SpireWalk
public import Exciton.HaloSeries

/-! Converting amplitude and mixed differences into a first difference. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Knots

variable {I : Type} [DecidableEq I] {F : (I → ℝ) → ℝ} {K : I → I → ℝ}

variable [Fintype I] {x y u v a b : I → ℝ} {c d : ℝ} {S : Finset I}

omit [Fintype I] in
theorem FlatBound.variation (hf : FlatBound F (fun _ _ => c)) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hb : ∀ x, |F x| ≤ d) (x : I → ℝ) (i : I) (v : ℝ) :
    |F (x+Pi.single i v) - F x| ≤ (2*d+2*c)*|v| := by
  refine global_coordinate ?_ x v
  intro t s hs
  by_cases he : s = 0
  · simp [he]
  let u : I → ℝ := Pi.single i s
  have h₂ (z : I → ℝ) : |F (z+u)+F (z-u)-2*F z| ≤ c*|s| * |s| := by
    have hh := hf.all (z-u) i i s s
    change |diff F (z-u+u) u - diff F (z-u) u| ≤ _ at hh
    simp only [diff,sub_add_cancel] at hh
    refine le_trans (le_of_eq ?_) hh
    congr 1
    ring
  have ht := Glide.increment_scaled (abs_nonneg s) (by linarith) hd
    (show 0 ≤ c*|s| * |s| by positivity) hb h₂ t
  exact le_of_mul_le_mul_left (ht.trans_eq (by ring)) (abs_pos.mpr he)

theorem FlatBound.osc (hf : FlatBound F (fun _ _ => c)) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hb : ∀ x, |F x| ≤ d) (x u : I → ℝ) :
    |F (x+u) - F x| ≤ (2*d+2*c)*∑ i, |u i| := by
  rw [mul_sum]
  exact from_one (fun y i => hf.variation hc hd hb y i (u i)) x

end Knots

end Exciton
