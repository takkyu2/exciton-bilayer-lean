module

public import Exciton.VortForms

/-! Diagonal coordinate estimates for sums of exact single-bond corrections. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

open Real Glaze Filter Topology
variable {φ ψ : Wind N → ℝ} {α β γ : ℝ} {w : Point N → ℝ}

variable {I : Type} [Fintype I] [DecidableEq I] {F : (I → ℝ) → ℝ} {K L : I → I → ℝ}
    {a : I → Point N} {T : Wind N →ₗ[ℝ] (I → ℝ)}

open Solis

theorem line_incr {f g : ℝ → ℝ} (h : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, |g t| ≤ α)
    (x y : ℝ) : |f (x+y) - f x| ≤ α * |y| := by
  have hh := (convex_univ (𝕜:=ℝ) (E:=ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f:=f) (C:=α) (fun t _ => (h t).differentiableAt)
    (fun t _ => by rw [(h t).deriv,Real.norm_eq_abs]; exact hg t)
    (Set.mem_univ x) (Set.mem_univ (x+y))
  simpa only [Real.norm_eq_abs,add_sub_cancel_left] using hh

theorem line_mixed {f g h : ℝ → ℝ} (hf : ∀ t, Second f g h t)
    (hh : ∀ t, |h t| ≤ α) (x u v : ℝ) :
    |f (x+v+u) - f (x+v) - (f (x+u)-f x)| ≤ α * |u| * |v| := by
  refine line_incr (f:=fun t => f (t+u) - f t) (g:=fun t => g (t+u)-g t) ?_
    (fun t => line_incr (fun z => (hf z).slope) hh t u) x v
  intro t
  have hd := (hf (t+u)).val.comp t ((hasDerivAt_id' t).add_const u)
  simp only [Function.comp_def,mul_one] at hd
  exact hd.sub (hf t).val

def onDiag (I : Type) [DecidableEq I] (α : ℝ) (i j : I) := if i=j then α else 0

theorem sum_entry (f : I → ℝ → ℝ) (i : I) (x : I → ℝ) (u : ℝ) :
    Knots.diff (fun v => ∑ j, f j (v j)) x (Pi.single i u) = f i (x i+u) - f i (x i) := by
  rw [Knots.diff,← sum_sub_distrib,sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  simp

theorem diag_flat (f g h : I → ℝ → ℝ) (hf : ∀ i t, Second (f i) (g i) (h i) t)
    (hh : ∀ i t, |h i t| ≤ α) :
    Knots.FlatBound (fun v => ∑ j, f j (v j)) (onDiag I α) := by
  intro x i j u v _ _
  rw [sum_entry,sum_entry]
  by_cases hij : i = j
  · subst j
    simpa only [onDiag,ite_true,Pi.add_apply,Pi.single_eq_same] using
      line_mixed (hf i) (hh i) (x i) u v
  simp [onDiag,hij]

theorem diag_schur (I : Type) [Fintype I] [DecidableEq I] (ha : 0 ≤ α) :
    Bath.RowCol (onDiag I α) α := by
  refine ⟨fun i j => ?_,fun i => ?_,fun j => ?_⟩ <;> simp [onDiag]
  split <;> simp only [ha, le_refl]

end Exciton.Boreas.Vortex
