module

public import Exciton.Stable
public import Exciton.ArrayWindow
public import Exciton.CanonicalFlow

/-! Holomorphic continuation of the canonical first derivative on a fixed disk after cooling at fixed volume. -/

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

theorem stable_model (hs : Small g Ω U) (ha : Within Ω A B w 1) (hb : 2000 ≤ β)
    (d : Pairing X) :
    Stable (qsum d) (weights (model d g Ω U A B w 1) β) β (4 * Fintype.card X) := by
  have hm := model_moves d g Ω U A B w 1
  have hn : β ≠ 0 := by linarith
  refine ⟨hb,fun z hz => ?_,fun z hz b => ?_,
    fun _ hy => (hs.mild ha d).center (drive_moves d g Ω U A B w 1) hb hy⟩
  · rw [series_partition hm hn]
    exact (hs.control ha hb hz d).1
  have ht := hs.control ha hb hz d
  rw [mean,series_partition hm hn,← count_trace hm hn,norm_div,
    div_le_iff₀ (norm_pos_iff.mpr ht.1),mul_comm]
  exact (count_cost _ d b).insert ht.2 (by linarith)

def response (d : Pairing X) (g : Net X E) (Ω : Finset E) (U β : ℝ) (A B : E → ℝ) (w : ℂ) :=
  -(traceAt d 0 (push d g Ω U β A B w) / traceAt d 0 (wave d g Ω U β A B w))

theorem response_disk (hs : Small g Ω U) (ha : ∀ i ∈ Ω, |A i| ≤ 1)
    (hb' : ∀ i ∈ Ω, |B i| ≤ 1) (hb : 2000 ≤ β)
    (hc : coldEnough β (4 * Fintype.card X)) {n : ℕ} (hcut : Sections d g Ω A B n) :
    DifferentiableOn ℂ (response d g Ω U β A B) (Metric.closedBall 0 1) ∧
      ∀ w : ℂ, ‖w‖ ≤ 1 → ‖response d g Ω U β A B w‖ ≤ 2 * (Ω.card / 4^n) := by
  have hw (w : ℂ) (h : ‖w‖ ≤ 1) : Within Ω A B w 1 := ⟨ha,hb',h,fun i _ => limited_one i⟩
  have hne (w : ℂ) (h : ‖w‖ ≤ 1) : traceAt d 0 (wave d g Ω U β A B w) ≠ 0 := by
    rw [← selected_trace]
    exact (stable_model hs (hw w h) hb d).nonzero hc
  constructor
  · have ht (f : ℂ → Op (Mode X)) (hf : Differentiable ℂ f) :
        Differentiable ℂ (fun v => traceAt d 0 (f v)) :=
      Expansion.diff_trace.comp (hf.const_mul _)
    have hd : Differentiable ℂ (fun v => model d g Ω U A B v 1) :=
      fun v => (flow_deriv d g Ω U A B v 1).differentiableAt
    have hf := ht (wave d g Ω U β A B) (Expansion.diff_exp.comp (hd.const_smul β))
    have hg := ht _ (push_diff d g Ω U β A B)
    exact (hg.differentiableOn.div hf.differentiableOn
      fun w h => hne w (by simpa using h)).neg
  intro w h
  rw [response,norm_neg,norm_div,div_le_iff₀ (norm_pos_iff.mpr (hne w h)),mul_comm]
  exact transfer (model_moves d g Ω U A B w 1) (by linarith)
    ((stable_model hs (hw w h) hb d).coefficient hc) _ (by positivity)
    (fun _ hz => hcut.signal_le hs (hw w h) hb hz)

variable [Fintype E] {m : ℕ} {c : ℝ}

theorem physical_response (hm : m ≤ Fintype.card X) (hb : 0 < β) (hc : 0 < c)
    (hf : ∀ s : ℝ, traceAt d 0 (wave d g Ω U β A B s) =
      (c:ℂ) * Z g m U β (s • A) (s • B)) (x : ℝ) :
    HasDerivAt (fun s : ℝ => free g m U β (s • A) (s • B))
      (response d g Ω U β A B x).re x := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (canonical_deriv d g Ω U β A B x)
  change HasDerivAt (fun t : ℝ => (traceAt d 0 (wave d g Ω U β A B t)).re)
    (β • traceAt d 0 (push d g Ω U β A B x)).re x at h
  simp only [hf,← Complex.ofReal_mul,Complex.ofReal_re,Complex.smul_re,smul_eq_mul] at h
  have hz := Z_pos g hm U β (x • A) (x • B)
  have hd := (h.div_const c)
  simp only [mul_div_cancel_left₀ _ hc.ne'] at hd
  unfold free
  convert (hd.log hz.ne').neg.div_const β using 1
  rw [response,hf,← Complex.ofReal_mul,Complex.neg_re,Complex.div_ofReal_re]
  field_simp

end Exciton.Cold
