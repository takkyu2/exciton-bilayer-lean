module

public import Exciton.VortCells

/-! Unfold the integer gradient sum at fixed curl, winding and marking. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

open Real Glaze
variable {C : Type} [Fintype C] {D R Λ : ℝ} {A : ι → ℝ}

variable (d : Ink ι C D R) {B : ℕ} {α : ℝ} {φ : Wind N → ℝ} {p : Wind N}

open MeasureTheory Filter Topology
variable {F : Pinned N ℝ → ℝ}

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem include_extend (v : Pinned N ℤ) :
    (fun x => ((extend v x : ℤ):ℝ)) = extend (includeZ v) := by
  funext x
  by_cases hx : x = 0
  · subst x; simp
  simp [extend,hx,includeZ]

omit [∀ i, NeZero (N i)] in
theorem sewn_lift (A : ι → ℝ) (Λ : ℝ) (u : Lines N) (b : Point N → ι → ℝ)
    (k : ι → ℤ) (f : Point N → ℝ) (hf : castLines (stripe N k) = level N k + delta f)
    (v : Pinned N ℤ) :
    lift A Λ (castLines (sew u (k,v))) b = lift A Λ (castLines u) b + winding A N Λ k +
      pinnedMap N A Λ (restrict0 f) + pinnedMap N A Λ (includeZ v) := by
  simp only [sew,cast_add,cast_delta,include_extend,hf,pinnedMap_apply,delta_extend_restrict,
    ← lift_level,← lift_add,add_zero]
  simp only [add_assoc]

theorem Ink.unfold_gradient (hφ : Continuous φ) (u : Lines N) (s : Coloring N C)
    (k : ι → ℤ) (hs : Summable fun j => d.cellTerm A Λ φ p (sew u (k,j),s)) :
    (∑' j, d.cellTerm A Λ φ p (sew u (k,j),s)) =
      d.factor s * anchored A Λ (shell φ)
        (lift A Λ (castLines u) (fun x => d.write (s x)) + winding A N Λ k + p) := by
  obtain ⟨f,hf⟩ := stripe_level N k
  let w := lift A Λ (castLines u) (fun x => d.write (s x)) + winding A N Λ k + p
  let a := w + pinnedMap N A Λ (restrict0 f)
  let g := fun t => d.factor s * shell φ (a + pinnedMap N A Λ t)
  have he (j : Pinned N ℤ) : d.cellTerm A Λ φ p (sew u (k,j),s) =
      ∫ t in cube (Free N), g (t+includeZ j) := by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [Ink.edgeTest,g,a,w,map_add,sewn_lift A Λ u _ k f hf]
    congr 2
    abel
  simp_rw [he] at hs ⊢
  have ht := tiled (f:=g) (continuous_const.mul (pinned_continuous hφ a))
    (fun t => (mul_pos (prod_pos (fun _ _ => d.pos _)) (shell_pos _ _)).le) hs
  rw [ht]
  change (∫ t, d.factor s * shell φ (a + pinnedMap N A Λ t)) = _
  rw [integral_const_mul]
  exact congrArg _ (anchored_translate A Λ (shell φ) w (restrict0 f))

end Exciton.Boreas.Vortex
