module

public import Exciton.CalmMean
public import Exciton.Metric

/-! A square-distance bound for the angular loss along a shortest walk on the torus. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
variable {K ρ : ι → ℝ} {ε : ℝ} {L : ℕ} {W : (Point N → ℝ) → ℝ}

open Spread
variable [NeZero L] {x y z : Point N} {k : ℕ}

theorem cost_triangle (x y k : ℝ) :
    k*(1-Real.cos (x+y)) ≤ ((k+1)*k)*(1-Real.cos x) + (k+1)*(1-Real.cos y) := by
  rw [Real.cos_add]
  have hx := congrArg ((k^2:ℝ) * ·) (Real.sin_sq_add_cos_sq x)
  have hy := Real.sin_sq_add_cos_sq y
  linarith only [hx,hy,sq_nonneg (k*Real.sin x-Real.sin y),
    sq_nonneg (k*(1-Real.cos x)+(1-Real.cos y))]

theorem bulk_chain (L : ℕ) [NeZero L] (hw : ∀ θ, 0 < W θ) (x y z : Point N) (k : ℝ) :
    k * (1 - bulkPhase L W x z) ≤ ((k+1)*k) * (1 - bulkPhase L W x y) +
      (k+1) * (1 - bulkPhase L W y z) := by
  simp only [← bond_averaged L hw,← angular_mul,← angular_add]
  refine angular_le _ hw fun θ => ?_
  simpa only [defectAngle,sub_add_sub_cancel] using cost_triangle (θ x - θ y) (θ y - θ z) k

theorem bulk_same (L : ℕ) [NeZero L] (hw : ∀ θ, 0 < W θ) (x : Point N) :
    bulkPhase L W x x = 1 := by
  simp only [bulkPhase,sub_self,Real.cos_zero,angular_const L hw]

theorem bulk_flip (L : ℕ) (W : (Point N → ℝ) → ℝ) (x y : Point N) :
    bulkPhase L W x y = bulkPhase L W y x := by
  unfold bulkPhase
  refine congrArg (angularMean L W) (funext fun θ => ?_)
  rw [← Real.cos_neg,neg_sub]

theorem along (hw : ∀ θ, 0 < W θ) (he : 0 ≤ ε)
    (ha : ∀ x : Point N, ∀ i, 1 - bulkPhase L W x (tip (x,i)) ≤ ε)
    (h : Walk (grid (S:=N) 0) k x y) :
    1 - bulkPhase L W x y ≤ (k:ℝ)^2 * ε := by
  induction h with
  | stay n x =>
    rw [bulk_same L hw,sub_self]
    positivity
  | @step k x z y h₁ hwk ih =>
    have hx : 1 - bulkPhase L W x z ≤ ε := by
      obtain ⟨⟨u,i⟩,h⟩ := h₁
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ha u i
      rw [bulk_flip]
      exact ha u i
    by_cases hk : k=0
    · subst k
      cases hwk
      simpa using hx
    have hp : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
    apply le_of_mul_le_mul_left _ hp
    rw [Nat.cast_succ]
    exact (bulk_chain L hw x z y k).trans ((add_le_add
      (mul_le_mul_of_nonneg_left hx (by positivity))
      (mul_le_mul_of_nonneg_left ih (by positivity))).trans (le_of_eq (by ring)))

theorem metric_bound (hw : ∀ θ, 0 < W θ) (he : 0 ≤ ε)
    (ha : ∀ x : Point N, ∀ i, 1 - bulkPhase L W x (tip (x,i)) ≤ ε)
    (x y : Point N) :
    1 - bulkPhase L W x y ≤ (distance x y:ℝ)^2 * ε :=
  along hw he ha (shortest 0 x y)

end Torus

end Exciton
