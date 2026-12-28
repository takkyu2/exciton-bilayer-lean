module

public import Exciton.PressureAt

/-! Returning both the first and second thermal derivatives to the physical fixed-number sector. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Weak

variable {X E : Type} [Fintype X] [DecidableEq X] {d : Pairing X}
    {g : Net X E} {Ω : Finset E} {x y : X} {u : Mode X} {p : Bool}
    {K : Op (Mode X)} {z : Source} {β U : ℝ} {A B : E → ℝ} {w : ℂ} {l : E → ℂ}
variable [Fintype E] {m : ℕ} {c D C : ℝ}

theorem current_compare (hg : Proper g)
    (hf : ∀ s : ℝ, traceAt d 0 (wave d g Ω U β A B s) =
      (c:ℂ) * Z g m U β (s • A) (s • B)) :
    c * (deriv (currentSum g m U β A B) 0).re =
      β * (traceAt d 0 (deriv (push d g Ω U β A B) 0)).re := by
  let R := fun w => traceAt d 0 (push d g Ω U β A B w)
  let T := currentSum g m U β A B
  have he (s : ℝ) : c * (T s).re = β * (R s).re := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (canonical_deriv d g Ω U β A B s)
    change HasDerivAt (fun t : ℝ => (traceAt d 0 (wave d g Ω U β A B t)).re)
      (β • R s).re s at h
    simp only [hf,← Complex.ofReal_mul,Complex.ofReal_re,Complex.smul_re,smul_eq_mul] at h
    exact ((currentSum_real hg m U β A B s).const_mul c).unique h
  have hl : HasDerivAt (fun t : ℝ => c * (T t).re) (c * (deriv T 0).re) 0 := by
    have h : HasDerivAt T (deriv T 0) ↑(0:ℝ) := by
      rw [Complex.ofReal_zero]; exact (currentSum_diff g m U β A B 0).hasDerivAt
    exact h.real_of_complex.const_mul c
  have hr : HasDerivAt R (traceAt d 0 (deriv (push d g Ω U β A B) 0)) ↑(0:ℝ) := by
    rw [Complex.ofReal_zero]
    exact weighted_deriv (push_diff d g Ω U β A B) _
  rw [funext he] at hl
  exact hl.unique (hr.real_of_complex.const_mul β)

theorem canonical_curvature (hg : Proper g) (hm : m ≤ Fintype.card X) (hb : 0 < β) (hc : 0 < c)
    (hf : ∀ s : ℝ, traceAt d 0 (wave d g Ω U β A B s) =
      (c:ℂ) * Z g m U β (s • A) (s • B))
    (he : ‖traceAt d 0 (deriv (push d g Ω U β A B) 0)‖ ≤
      ‖traceAt d 0 (exp (β • model d g Ω U 0 0 0 1))‖ * D) :
    |curvature g m U β A B| ≤ D := by
  have hz := Z_pos g hm U β 0 0
  have h₀ := hf 0
  simp only [wave,Complex.ofReal_zero,model_zero d g Ω U A B,zero_smul] at h₀
  rw [h₀,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hc,abs_of_pos hz] at he
  have h := (Complex.abs_re_le_norm _).trans he
  rw [curvature_eq hg hm,abs_div,abs_div,abs_neg,abs_of_pos hz,abs_of_pos hb,
    div_le_iff₀ hb,div_le_iff₀ hz]
  apply le_of_mul_le_mul_left _ hc
  rw [← abs_of_pos hc,← abs_mul,current_compare hg hf,abs_mul,abs_of_pos hb,abs_of_pos hc]
  exact (mul_le_mul_of_nonneg_left h hb.le).trans_eq (by ring)

omit [Fintype E] in
theorem response_transfer (hb : 2000 ≤ β) {n : ℕ} (hs : Small g Ω U)
    (ha : ∀ i ∈ Ω, |A i| ≤ 1) (ha' : ∀ i ∈ Ω, |B i| ≤ 1)
    (hcut : Sections d g Ω A B n)
    (hp : CoefficientBound (qsum d) (weights (model d g Ω U 0 0 0 1) β) β C) :
    ‖traceAt d 0 (deriv (push d g Ω U β A B) 0)‖ ≤
      ‖traceAt d 0 (exp (β • model d g Ω U 0 0 0 1))‖ * (C * (Ω.card / 4^n)) := by
  rw [← selected_trace,← selected_trace]
  apply hp _ _ (by positivity)
  intro z hz
  rw [slope_series d g Ω U (by linarith : β ≠ 0),
    series_partition (model_moves d g Ω U 0 0 0 1) (by linarith)]
  exact hcut.slope hs ha ha' hb hz

end Exciton.Cold
