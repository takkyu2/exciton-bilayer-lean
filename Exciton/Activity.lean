module

public import Exciton.Explore
public import Exciton.Schwarz
public import Exciton.Bounds

/-! Analytic activities with a full Hermitian reference matrix. The trace can be in any fixed charge sector. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Expansion
open Classical

open NormedSpace
open scoped Matrix.Norms.Operator

variable {E J : Type} [Fintype J] [DecidableEq J]
    {A B L : Mat J} {c l : ℝ}

theorem trace_near [Nonempty J] (ha : A.IsHermitian) (hb : Bound (B-A) c)
    (hl : Bound L l) (hl' : 0 ≤ l) :
    ‖(exp B * L).trace‖ ≤ l * (Real.exp c * (exp A).trace.re) := by
  have he : symmPart B = A + symmPart (B-A) := by
    simp only [symmPart,conjTranspose_sub,ha.eq,smul_sub]
    module
  have h₁ : (symmPart (B-A)).IsHermitian := by
    simp [Matrix.IsHermitian,symmPart,add_comm]
  have h₂ : Bound (symmPart (B-A)) c := by
    apply ((hb.real (1/2)).add (hb.adj.real (1/2))).mono
    norm_num
    linarith
  refine (insertion hl hl' _).trans (mul_le_mul_of_nonneg_left ?_ hl')
  rw [he]
  exact pressure_cost ha h₁ h₂

def active (Ω : Finset E) (W : Mat J) (V : E → Mat J) (y : E → ℂ) :=
  W + ∑ i ∈ Ω, (y i - 1) • V i

def moment (Ω : Finset E) (W : Mat J) (V : E → Mat J) (L : (E → ℂ) → Mat J) (y : E → ℂ) :=
  (exp (active Ω W V y) * L y).trace

theorem diff_exp : Differentiable ℂ (exp : Mat J → Mat J) :=
  fun x => (exp_analytic (𝕂 := ℂ) x).differentiableAt

omit [DecidableEq J] in
theorem diff_trace : Differentiable ℂ (Matrix.trace : Mat J → ℂ) :=
  (traceLinearMap J ℂ ℂ).toContinuousLinearMap.differentiable

variable [DecidableEq E] {C : ℕ} {Ω I T : Finset E} {W : Mat J}
    {V : E → Mat J} {obs : (E → ℂ) → Mat J}

theorem moment_along (Ω : Finset E) (W : Mat J) (V : E → Mat J)
    (ho : ∀ (x : E → ℂ) (i : E), Differentiable ℂ fun z : ℂ => obs (x + z • mask {i})) :
    Along (moment Ω W V obs) := by
  intro x i
  apply diff_trace.comp
  refine (diff_exp.comp ?_).mul (ho x i)
  unfold active
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  fun_prop

omit [Fintype J] [DecidableEq J] in
theorem active_mask (Ω : Finset E) (W : Mat J) (V : E → Mat J) (S : Finset E) :
    active Ω W V (mask S) = W - ∑ i ∈ Ω \ S, V i := by
  rw [active,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  rw [← filter_notMem_eq_sdiff,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [mask,hi]

omit [Fintype J] [DecidableEq J] in
theorem active_full (Ω : Finset E) (W : Mat J) (V : E → Mat J) :
    active Ω W V (mask Ω) = W := by simp [active_mask]

omit [DecidableEq J] in
theorem active_cost (hI : I ⊆ Ω)
    (hw : Bound (W-A) c) (hv : ∀ i ∈ Ω, Bound (V i) (allowance C))
    {y : E → ℂ} (hy : ∀ i ∈ I, ‖y i‖ ≤ radius C) (hx : ∀ i ∉ I, y i = mask T i) :
    Bound (active Ω W V y - A) (c + (I.card + (Ω \ (I ∪ T)).card * cost C)) := by
  rw [active,add_sub_right_comm]
  apply hw.add
  let D := Ω \ (I ∪ T)
  have he : (∑ i ∈ Ω, (y i - 1) • V i) =
      (∑ i ∈ I, (y i - 1) • V i) + ∑ i ∈ D, (y i - 1) • V i := by
    rw [← sum_union (show Disjoint I D from disjoint_left.mpr fun _ hi h =>
      (mem_sdiff.mp h).2 (mem_union_left _ hi))]
    symm
    refine sum_subset (union_subset hI sdiff_subset) ?_
    intro i hi hn
    have hnI : i ∉ I := fun h => hn (mem_union_left _ h)
    have ht : i ∈ T := by
      by_contra hnT
      exact hn (mem_union_right _ (mem_sdiff.mpr ⟨hi,by simp [hnI,hnT]⟩))
    simp [hx i hnI,mask,ht]
  rw [he]
  apply Bound.add
  · have h : ∀ i ∈ I, Bound ((y i - 1) • V i) 1 := by
      intro i hi
      apply ((hv i (hI hi)).smul _).mono
      have hu : ‖y i - 1‖ ≤ radius C + 1 := by
        simpa using (norm_sub_le (y i) 1).trans (add_le_add_left (hy i hi) _)
      refine (mul_le_mul_of_nonneg_right hu (allowance_pos C).le).trans_eq ?_
      rw [allowance,mul_one_div_cancel (by linarith [radius_gt C])]
    simpa using Bound.sum I (r := fun _ => 1) h
  · have h : ∀ i ∈ D, Bound ((y i - 1) • V i) (cost C) := by
      intro i hi
      obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
      have hni : i ∉ I := fun h => hi' (mem_union_left _ h)
      have hnt : i ∉ T := fun h => hi' (mem_union_right _ h)
      simpa [hx i hni,mask,hnt] using (hv i hi).neg.mono (allowance_le_cost C)
    simpa using Bound.sum D (r := fun _ => cost C) h


theorem schwarz_factor (C : ℕ) : Real.exp 1 * (2 / radius C) ≤ small C := by
  have hu := use_pos C
  rw [radius,small]
  field_simp
  linarith [Real.exp_one_lt_d9]

theorem mask_le (C : ℕ) (T : Finset E) (i : E) : ‖mask T i‖ ≤ radius C := by
  by_cases hi : i ∈ T <;> simp only [mask,hi,↓reduceIte,norm_zero,norm_one] <;>
    linarith [radius_gt C]

theorem control_moment [Nonempty J] (ha : A.IsHermitian) (hz : 0 ≤ (exp A).trace.re)
    (hw : Bound (W-A) c) (hv : ∀ i ∈ Ω, Bound (V i) (allowance C)) (hl : 0 ≤ l)
    (ho : ∀ (x : E → ℂ) (i : E), Differentiable ℂ fun z : ℂ => obs (x + z • mask {i}))
    (hl' : ∀ y, (∀ i ∈ Ω, ‖y i‖ ≤ radius C) → Bound (obs y) l) :
    Control (mixed (fun S => moment Ω W V obs (mask S))) Ω
      (l * (Real.exp c * (exp A).trace.re)) C := by
  intro I hI T _ hd
  let D := (Ω \ (I ∪ T)).card
  have hex (y : E → ℂ) (hy : ∀ i ∈ I, ‖y i‖ ≤ radius C)
      (hx : ∀ i ∉ I, y i = mask T i) :
      ‖moment Ω W V obs y‖ ≤ l * (Real.exp (c + (I.card + D * cost C)) * (exp A).trace.re) :=
    trace_near ha (active_cost hI hw hv hy hx) (hl' y fun i _ => by
      by_cases hi : i ∈ I
      · exact hy i hi
      rw [hx i hi]
      exact mask_le C _ _) hl
  refine (subtotal_disk (moment_along Ω W V ho) (radius_gt C) hd hex).trans ?_
  rw [Real.exp_add,Real.exp_add,Real.exp_nat_mul,← mul_one (I.card:ℝ),Real.exp_nat_mul]
  have h₀ := (miss_pos C).le
  have h₁ := pow_le_pow_left₀ (show 0 ≤ Real.exp 1 * (2 / radius C) by
    have : 0 < radius C := by linarith [radius_gt C]
    positivity) (schwarz_factor C) I.card
  calc
    _ = l * (Real.exp c * (exp A).trace.re) * miss C ^ D *
        (Real.exp 1 * (2 / radius C)) ^ I.card := by rw [miss,mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)

end Expansion
end Exciton
