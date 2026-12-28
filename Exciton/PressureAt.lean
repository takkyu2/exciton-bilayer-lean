module

public import Exciton.Slope
public import Exciton.Fugacity

/-! Charge selection commutes with the thermal derivative. The same matrix derivative works at every complex fugacity. -/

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

theorem pressure_with {J : Type} [Fintype J] [DecidableEq J]
    {L : ℝ → Mat J} {x : ℝ} {B D : Mat J}
    (hd : HasDerivAt L B x) (hc : Commute D (L x)) :
    HasDerivAt (fun t => (D * exp (L t)).trace) (D * (exp (L x) * B)).trace x := by
  let M := L x
  have he : D * duhamel M B M = duhamel M (D*B) M := by
    have h := (ContinuousLinearMap.mul ℝ (Mat J) D).intervalIntegral_comp_comm
      ((bridge_cont M B M).intervalIntegrable (0 : ℝ) 1 (μ := MeasureTheory.volume))
    simp only [ContinuousLinearMap.mul_apply'] at h
    unfold duhamel
    rw [← h]
    congr 1
    funext t
    rw [bridge,bridge,← Matrix.mul_assoc,← Matrix.mul_assoc,
      (hc.smul_right t).exp_right.eq,Matrix.mul_assoc _ D]
  have ht := (traceLinearMap J ℝ ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
    ((duhamel_deriv hd).const_mul D)
  change HasDerivAt (fun t => (D * exp (L t)).trace) (D * duhamel M B M).trace x at ht
  rw [he,duhamel_trace,← Matrix.mul_assoc,← hc.exp_right.eq,Matrix.mul_assoc] at ht
  exact ht

theorem along_real {J : Type} [Fintype J] [DecidableEq J] {f : ℂ → Mat J} {x : ℝ}
    {M : Mat J} (h : HasDerivAt f M ↑x) : HasDerivAt (fun t : ℝ => f ↑t) M x := by
  have hh : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := by
    simpa using! (Complex.ofRealCLM.hasDerivAt (x := x))
  simpa only [one_smul] using! h.scomp x hh

def wave (d : Pairing X) (g : Net X E) (Ω : Finset E) (U β : ℝ) (A B : E → ℝ) (w : ℂ) :=
  exp (β • model d g Ω U A B w 1)

def push (d : Pairing X) (g : Net X E) (Ω : Finset E) (U β : ℝ) (A B : E → ℝ) (w : ℂ) :=
  wave d g Ω U β A B w * flow d g Ω A B w 1

theorem canonical_deriv (d : Pairing X) (g : Net X E) (Ω : Finset E) (U β : ℝ)
    (A B : E → ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => traceAt d 0 (wave d g Ω U β A B t))
      (β • traceAt d 0 (push d g Ω U β A B x)) x := by
  have h := pressure_with ((along_real (flow_deriv d g Ω U A B x 1)).const_smul β)
    (((model_moves d g Ω U A B x 1).real β).comm 0).symm
  simpa only [Matrix.mul_smul,trace_smul] using! h

theorem push_diff (d : Pairing X) (g : Net X E) (Ω : Finset E) (U β : ℝ) (A B : E → ℝ) :
    Differentiable ℂ (push d g Ω U β A B) := by
  have h : Differentiable ℂ (fun v => model d g Ω U A B v 1) :=
    fun v => (flow_deriv d g Ω U A B v 1).differentiableAt
  have ht := (Expansion.diff_exp.comp (h.const_smul β)).mul (flow_diff d g Ω A B 1)
  exact ht

theorem weighted_deriv {J : Type} [Fintype J] [DecidableEq J] {f : ℂ → Mat J}
    (h : Differentiable ℂ f) (M : Mat J) :
    HasDerivAt (fun w => (M * f w).trace) (M * deriv f 0).trace 0 :=
  (traceLinearMap J ℂ ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    ((h 0).hasDerivAt.const_mul M)

theorem slope_series (d : Pairing X) (g : Net X E) (Ω : Finset E) (U : ℝ)
    (hb : β ≠ 0) (A B : E → ℝ) (z : Source) :
    series (qsum d) (deriv (push d g Ω U β A B) 0).diag z =
      deriv (signal d g Ω U A B β z 1) 0 := by
  have he : signal d g Ω U A B β z 1 =
      fun w => (exp (source d z) * push d g Ω U β A B w).trace := by
    funext w
    rw [signal,kernel,shift_heat (model_moves d g Ω U A B w 1) hb,Matrix.mul_assoc]
    rfl
  rw [he,series_trace]
  exact (weighted_deriv (push_diff d g Ω U β A B) _).deriv.symm

end Exciton.Cold
