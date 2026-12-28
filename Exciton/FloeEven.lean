module

public import Exciton.FloeMax

/-! Reversal of all bond angles commutes with the exterior circle average and each restoration. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Real Glaze Knots Torus.Trails
variable {G : ℂ → (Point N → ℝ) → ℝ} {c ξ η u v : ℝ} {i₀ j₀ : Point N} {k : ℕ}
    {e f : Edge N} {A : Edge N → ℝ} {Q : ι → Arc} {p : Wind N}

variable {I : Type} [DecidableEq I] {H : (I → ℝ) → ℝ}

theorem limb_even (hc : Knots.Cycle H) (he : ∀ x, H (-x) = H x) (s : Finset I) (x : I → ℝ) :
    limb H s (-x) = limb H s x := by
  have hw (t : ℝ) : H (Knots.pool s (-x) t) = H (Knots.pool s x (2*π-t)) := by
    rw [← he (Knots.pool s (-x) t)]
    symm
    apply hc
    intro i
    by_cases hi : i ∈ s
    · exact Or.inl (by simp [Knots.pool,hi])
    exact Or.inr (by simp [Knots.pool,hi]; ring)
  unfold limb circleAvg
  simp_rw [hw]
  rw [intervalIntegral.integral_comp_sub_left (fun t => H (Knots.pool s x t)) (2*π),
    sub_self,sub_zero]

theorem layers_even (hc : Knots.Cycle H) (he : ∀ x, H (-x) = H x)
    (l : I → I → ℕ) (i : I) (s : Finset I) (k : ℕ) (x : I → ℝ) :
    layerAt H l i s k (-x) = layerAt H l i s k x := by
  cases k <;> simp only [layerAt,raiseAt,limb_even hc he]

theorem chart_flip (i : Point N) (k : ℕ) (A : Edge N → ℝ) :
    Trails.chart i k (-A) = -Trails.chart i k A := by
  have hz := chart_add i k 0 0
  rw [zero_add] at hz
  have hh := chart_add i k (-A) A
  rw [neg_add_cancel] at hh
  apply eq_neg_of_add_eq_zero_left
  rw [← hh]
  exact add_left_cancel ((Eq.symm hz).trans (add_zero _).symm)

theorem spread_even (hc : Knots.Cycle (G ξ)) (he : ∀ t, G ξ (-t) = G ξ t) (A : Edge N → ℝ) :
    spread G ξ (-A) = spread G ξ A := by
  simp only [spread,portion,transfer,chart_flip,withLayer,layers_even hc he]

theorem fixed_even (hc : Knots.Cycle (G ξ)) (he : ∀ t, G ξ (-t) = G ξ t)
    (Q : ι → Arc) (p : Wind N) : fixedFee Q G ξ (-p) = fixedFee Q G ξ p := by
  rw [fixedFee,fixedFee,fee_even,map_neg,spread_even hc he]

end Exciton.Boreas.Vortex
