module

public import Exciton.HaloOrder

/-! Localization and shift invariance of each radial increment. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Knots

variable {I : Type} [DecidableEq I] {F : (I → ℝ) → ℝ} {K : I → I → ℝ}

variable [Fintype I] {x y u v a b : I → ℝ} {c d : ℝ} {S : Finset I}
variable {i j : I} {T B : Finset I} {k : ℕ} {r : ℝ}

variable {l : I → I → ℕ}

omit [Fintype I] in
theorem raise_bound (hl : l i i = 0)
    (he : ∀ j, l i j ≤ k+1 → x j = y j) :
    raiseAt F l i S k x = raiseAt F l i S k y := by
  have hf (T : Finset I) (hT : ∀ o ∈ T, l i o ≤ k+1) :
      limb F T x = limb F T y := by
    refine congrArg circleAvg (funext fun c => congrArg F (funext fun j => ?_))
    by_cases hj : j ∈ T <;> simp [pool,hj]
    exact he j (hT j hj)
  have hs (o) (ho : o ∈ nearBy l i S k) := (mem_filter.mp ho).2
  exact congrArg₂ (· - ·) (hf _ (by
    intro o ho
    rcases mem_insert.mp ho with rfl|ho
    · simp [hl]
    exact hs o ho)) (hf _ hs)

omit [Fintype I] in
theorem layer_bound (hl : l i i = 0) (he : ∀ j, l i j ≤ k+1 → x j = y j) :
    layerAt F l i S k x = layerAt F l i S k y := by
  cases k with
  | zero => exact raise_bound hl he
  | succ k =>
    exact congrArg₂ (· - ·) (raise_bound hl he)
      (raise_bound hl (fun j hj => he j (hj.trans (Nat.le_succ _))))

omit [Fintype I] in
theorem layer_rigid (hf : Cycle F) (hr : Rigid F) (i : I) (S : Finset I) (k : ℕ) :
    Rigid (layerAt F l i S k) := by
  intro t c
  cases k <;> simp only [layerAt,raiseAt,hf.rigid_limb hr _ t c]

omit [Fintype I] in
theorem layer_cycle (hf : Cycle F) (i : I) (S : Finset I) (k : ℕ) :
    Cycle (layerAt F l i S k) := by
  intro x y he
  cases k <;> simp only [layerAt,raiseAt,hf.of_limb _ x y he]

end Knots

end Exciton
