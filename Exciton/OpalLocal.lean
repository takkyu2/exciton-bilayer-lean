module

public import Exciton.OpalFactor

/-! Insert a small local multiplier at a bounded relative cost. -/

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

variable {φ : (E → ℝ) → ℝ} {U V T : E → ℂ} {q q' : ℂ}
open scoped ComplexConjugate

variable {P : E → ℂ} {α β γ ε τ η κ δ : ℝ}

variable {m₀ n₀ j₀ : ℕ} {l₀ : List E}

theorem PureTone.local_compare (hu : PureTone P U) (hh : SmallFactor W T α η K)
    (ha : 0 ≤ α) (hτ : η ≤ τ) (hs : η ≤ 1/1000) :
    Comparison W P U (fun z => U z*T z) (fun _ => 1) α τ η K 1 := by
  have hn := hh.nn
  have hb := hu.beam W ha (hn.trans hτ)
  have hv := hu.product hh ha le_rfl
  refine ⟨⟨hb,hv.tone,hn,hs,fun q y x => ?_⟩,gentle_one _ ha hn hs,
    (norm_nonneg _).trans (hh.bound 0),Or.inr rfl,fun x => ?_⟩
  · rw [rest_residual hu.tone hv.tone,show rest U (P y) y x = 0 by rw [rest,hu.exact_deriv,sub_self],mul_zero,sub_zero]
    apply (hv.move y x).trans
    have he := mul_nonneg (mul_nonneg (hn.trans hτ)
      (norm_nonneg (residual U (fun z => U z*T z) q x))) (mul_nonneg ha (norm_nonneg (W y)))
    linarith only [he]
  rw [residual,one_mul,← mul_sub_one,norm_mul,hu.unit,one_mul,mul_one,mul_one]
  exact hh.bound x

variable [FiniteDimensional ℝ E]

theorem Process.local_bound (t₀ : Process W P τ f l α γ n₀) (hu : PureTone P U)
    (hh : SmallFactor W T α η K) (ha : 0 ≤ α) (hτ : η ≤ τ) (hs : η ≤ 1/1000) (x : E) :
    ‖glint l f (fun z => U z*T z) x - glint l f U x‖ ≤
      (K+1000*η*(K+1))*‖glint l f U x‖ := by
  have hk : examine l f (fun _ => 1) = fun _ => 1 := by
    clear hh hu ha hτ hs
    induction t₀ with
    | stop => rfl
    | step e hl hc _ _ ih =>
      obtain ⟨_,_,_,he⟩ := e.lantern hl hc
      rw [examine_append,show examine _ _ (fun _ => 1) = fun _ => 1 from
        funext fun x => (he.mean x).fixed 1]
      exact ih
  have he := t₀.compare (hu.local_compare hh ha hτ hs) zero_lt_one
    (fun z => (hu.unit z).ge) x
  simpa only [residual,one_mul,norm_one,hk,mul_one] using he

end Exciton.Glaze
