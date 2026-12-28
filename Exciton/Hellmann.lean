module

public import Exciton.MovingState

/-! Matrix form of the Hellmann–Feynman identity and its differentiated numerator. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace EdgeLimit

open Cold Magnet Filter Topology
open scoped ComplexOrder ComplexConjugate ContDiff
variable {I : Type} [Fintype I] [DecidableEq I] {v w : I → ℂ}
    {D B : Mat I} {c t : ℝ} {L : ℝ → Mat I} {e : ℝ → ℝ}
variable {X : Type} [Fintype X] {P : X → Mat I} {U : ℝ}
    {K R : ℝ → Mat I} {M N W F T J : Mat I}

theorem force_identity (hp : ∀ x, (P x).IsHermitian)
    (hk : (K t).IsHermitian) (hl : (L t).IsHermitian)
    (dk : DifferentiableAt ℝ K t) (dl : DifferentiableAt ℝ L t) (dr : DifferentiableAt ℝ R t)
    (de : DifferentiableAt ℝ e t)
    (h : ∀ᶠ s in 𝓝 t, applyH P U (K s) (L s) (R s) = e s • R s) :
    ((R t)ᴴ * step (deriv K t) (deriv L t) (R t)).trace =
      deriv e t • ((R t)ᴴ * R t).trace := by
  have hx := moving P U dk dl dr de h
  have hs := congrArg (fun M => ((R t)ᴴ * M).trace) hx
  simp only [Matrix.mul_add,trace_add,apply_exchange P U,← apply_adj hk hl hp,
    h.self_of_nhds,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,trace_smul] at hs
  exact add_left_cancel hs

omit [DecidableEq I] in
theorem dot_deriv (h : HasDerivAt R M t) :
    HasDerivAt (fun s => (R s).trace) M.trace t :=
  (traceLinearMap I ℝ ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ h

theorem step_deriv (hk : HasDerivAt K T t) (hl : HasDerivAt L J t) (hr : HasDerivAt R W t) :
    HasDerivAt (fun s => step (K s) (L s) (R s))
      (step (K t) (L t) W + step T J (R t)) t := by
  convert (hk.mul hr).add (hr.mul hl) using 1 <;> try rfl
  unfold step
  abel

theorem force_deriv (hk : HasDerivAt K T t) (hl : HasDerivAt L J t) (hr : HasDerivAt R W t) :
    HasDerivAt (fun s => ((R s)ᴴ * step (K s) (L s) (R s)).trace)
      (Wᴴ * step (K t) (L t) (R t) + (R t)ᴴ *
        (step (K t) (L t) W + step T J (R t))).trace t :=
  dot_deriv (hr.star.mul (step_deriv hk hl hr))


end EdgeLimit

end Exciton
