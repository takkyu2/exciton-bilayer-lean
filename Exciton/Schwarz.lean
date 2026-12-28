module

public import Exciton.Mixed

/-! A finite, multivariate Schwarz estimate. All unmarked coefficients stay fixed. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Expansion
open Classical

variable {E : Type} [DecidableEq E] {I T : Finset E} {f : (E → ℂ) → ℂ}
variable {R M : ℝ}

def mask (S : Finset E) (e : E) : ℂ := if e ∈ S then 1 else 0

theorem mask_disjoint (h : Disjoint I T) : mask (I ∪ T) = mask I + mask T := by
  ext e
  by_cases he : e ∈ I
  · simp [mask,he,disjoint_left.mp h he]
  simp [mask,he]

def Along (f : (E → ℂ) → ℂ) := ∀ (x : E → ℂ) (i : E),
  Differentiable ℂ fun z : ℂ => f (x + z • mask {i})

theorem schwarz_step {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hR : 1 < R)
    (h : ∀ z, ‖z‖ ≤ R → ‖g z‖ ≤ M) : ‖g 1 - g 0‖ ≤ 2 * M / R := by
  have hm : Set.MapsTo g (Metric.ball 0 R) (Metric.closedBall (g 0) (2 * M)) := by
    intro z hz
    rw [Metric.mem_closedBall,dist_eq_norm,two_mul]
    rw [Metric.mem_ball,dist_zero_right] at hz
    exact (norm_sub_le ..).trans (add_le_add (h z hz.le) (h 0 (by rw [norm_zero]; linarith)))
  have h₁ := Complex.dist_le_div_mul_dist_of_mapsTo_ball hg.differentiableOn hm
    (show (1:ℂ) ∈ Metric.ball 0 R by simpa using hR)
  simpa only [dist_eq_norm,sub_zero,norm_one,mul_one] using h₁

theorem mixed_disk (hf : Along f) (hR : 1 < R) (I : Finset E) (x : E → ℂ)
    (hx : ∀ i ∈ I, x i = 0)
    (h : ∀ y : E → ℂ, (∀ i ∈ I, ‖y i‖ ≤ R) → (∀ i ∉ I, y i = x i) → ‖f y‖ ≤ M) :
    ‖mixed (fun S => f (mask S + x)) I‖ ≤ M * (2 / R) ^ I.card := by
  induction I using Finset.induction_on generalizing x with
  | empty =>
    rw [mixed_empty,card_empty,pow_zero,mul_one,show mask (∅ : Finset E) = 0 by ext; simp [mask],
      zero_add]
    exact h x (by simp) (by simp)
  | @insert e I he ih =>
    let g (z : ℂ) := mixed (fun S => f (mask S + (x + z • mask {e}))) I
    have hd : Differentiable ℂ g := by
      unfold g mixed
      refine Differentiable.fun_sum fun S _ => ?_
      simp_rw [← add_assoc]
      exact (hf _ _).const_mul _
    have hg (z : ℂ) (hz : ‖z‖ ≤ R) : ‖g z‖ ≤ M * (2 / R) ^ I.card := by
      apply ih
      · intro i hi
        have hne : i ≠ e := by rintro rfl; contradiction
        simp [mask,hne,hx i (mem_insert_of_mem hi)]
      intro y hy ho
      refine h y ?_ ?_
      · intro i hi
        rcases mem_insert.mp hi with rfl|hi
        · simpa [ho i he,hx i (mem_insert_self ..),mask] using hz
        exact hy i hi
      intro i hi
      have hne : i ≠ e := fun hh => hi (mem_insert.mpr (.inl hh))
      rw [ho i (fun hh => hi (mem_insert_of_mem hh))]
      simp [mask,hne]
    have h₀ : g 0 = mixed (fun S => f (mask S + x)) I := by simp [g]
    have h₁ : g 1 = mixed (fun S => f (mask (insert e S) + x)) I := by
      apply mixed_congr
      intro S hS
      have hn := disjoint_singleton_right.mpr (show e ∉ S from fun hs => he (hS hs))
      rw [one_smul,← union_singleton,mask_disjoint hn]
      abel_nf
    have hw := schwarz_step hd hR hg
    rw [h₁,h₀] at hw
    rw [mixed_insert _ he,card_insert_of_notMem he,pow_succ]
    exact hw.trans_eq (by ring)

theorem subtotal_disk (hf : Along f) (hR : 1 < R) (hIT : Disjoint I T)
    (h : ∀ y : E → ℂ, (∀ i ∈ I, ‖y i‖ ≤ R) → (∀ i ∉ I, y i = mask T i) → ‖f y‖ ≤ M) :
    ‖subtotal (mixed (fun S => f (mask S))) I T‖ ≤ M * (2 / R) ^ I.card := by
  rw [subtotal_eq _ hIT]
  have he := mixed_congr (I := I) (f := fun S => f (mask (S ∪ T)))
    (g := fun S => f (mask S + mask T))
    (fun S hS => by rw [mask_disjoint (hIT.mono_left hS)])
  rw [he]
  exact mixed_disk hf hR I _ (fun i hi => by simp [mask,disjoint_left.mp hIT hi]) h

end Expansion
end Exciton
