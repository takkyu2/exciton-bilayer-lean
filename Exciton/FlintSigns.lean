module

public import Exciton.FlintBase

/-! Control the covariance of the pair of stage averages in the sign configuration. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {r h : E → ℝ} {b : E → E} {l m : List E}

open Bath Function
variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] [Nonempty T]
    {R : I → I → ℝ} {d₀ d₁ : I → ℝ} {ρ r₀ : (I → T) → ℝ} {q : (I → T) → E}
    {V : I → T → E} {k : I → T → ℝ}
    {P Q : I → E →ₗ[ℝ] E} {α β γ : ℝ}

variable {Ω Ω' Ω'' : (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop}

variable {b' : E → E} {u₀ : E → ℝ}

variable [FiniteDimensional ℝ E]

theorem Passage.signs (a₀ : Passage Ω Ω' l L V P Q R α β)
    (hq : ∀ i, Routes Ω l (1/16) (Q i) 0)
    (hf : Base Ω f g H d) (hd : d + 64*(α*β)^2 ≤ 1/12000) (k : I → T → ℝ)
    (hm : Reciprocal Ω' W M) (hz : L z = z) (hw : L w = w)
    (h₁ : ‖W z‖ ≤ K) (h₂ : ‖M w‖ ≤ c) (hr : Recorded Ω H d z u r)
    (hh : Recorded Ω H d w v h) (x : E) :
    Ineq (fun t => elect L (sweep l f) t (Bath.total V) (Bath.total k) x)
      (examine l f r) (examine l f h) (K*c) := by
  have h₀ := hf.jet.nn
  have hs : d ≤ 1/16 := by linarith only [hd,sq_nonneg (α*β)]
  obtain ⟨g',H',j,_,hg,hb⟩ := hf.enter hs a₀.frame
  have hl : Layer P Q L V H' R α β := by
    refine ⟨a₀.mirror,a₀.nn,a₀.pos,a₀.rates,a₀.dist,a₀.dual,a₀.small,fun i x y => ?_⟩
    have ht := hg _ _ ((a₀.tests i).reduce h₀ hs) x
    exact (Expense.base ht h₀ y).trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith))
  have ha {v : ℝ} {r : E → ℝ} {z : E} (hz : L z = z) (hr : Recorded Ω H d z v r) :
      ∃ b, Traced (examine l f r) b ∧ ∀ i x, ‖Q i (b x)‖ ≤ ‖Q i (L z)‖ := by
    obtain ⟨_,b,ht,hc⟩ := hb _ _ _ hr
    refine ⟨b,ht,fun i x => ?_⟩
    rw [hz]
    have hv := Expense.at_test (hc _ _ ((hq i).reduce h₀ hs) x) h₀ (norm_nonneg _)
    simp only [augment,map_zero,zero_add] at hv
    exact hv.trans (mul_le_of_le_one_left (norm_nonneg _) (by linarith))
  obtain ⟨_,hr',h₃⟩ := ha hz hr
  obtain ⟨_,hh',h₄⟩ := ha hw hh
  apply (hl.dual_cost j hr' hh' (a₀.next _ _ hm.left).1 hm.cancel h₃ h₄ k x).trans
  have hp : 2*(α*β)^2 ≤ 1 := by linarith only [h₀,hd]
  have hk := (norm_nonneg _).trans h₁
  linarith only [mul_le_mul h₁ h₂ (norm_nonneg _) hk,
    mul_le_mul_of_nonneg_right hp (mul_nonneg (norm_nonneg (W z)) (norm_nonneg (M w)))]

end Exciton.Glaze
