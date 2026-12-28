module

public import Exciton.Hellmann

/-! First-order response of the eigenmatrix determines the energy Hessian. -/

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

structure Tangent (P : X → Mat I) (U c : ℝ) (D M T F J : Mat I) (y : ℝ) (W : Mat I) : Prop where
  motion : applyH P U D D W + step T F M = c • W
  second : (Wᴴ * step T F M + M * (step T F W + step J J M)).trace = (y : ℂ)

theorem tangent_of_eigen (hp : ∀ x, (P x).IsHermitian)
    (hk : ∀ s, (K s).IsHermitian) (hl : ∀ s, (L s).IsHermitian)
    (dk : ContDiff ℝ ∞ K) (dl : ContDiff ℝ ∞ L)
    (de : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ e t)
    (d₂ : DifferentiableAt ℝ (deriv e) 0) (d₁ : deriv e 0 = 0)
    (he : ∀ᶠ t in 𝓝 0, DifferentiableAt ℝ R t ∧ applyH P U (K t) (L t) (R t) = e t • R t)
    (hR : R 0 = M) (hm : M.IsHermitian) (hn : (M*M).trace = 1)
    (h₀ : L 0 = K 0) (hj : deriv (deriv L) 0 = deriv (deriv K) 0) :
    Tangent P U (e 0) (K 0) M (deriv K 0) (deriv L 0) (deriv (deriv K) 0)
      (deriv (deriv e) 0) (deriv R 0) := by
  obtain ⟨h₁,h₂⟩ := contDiff_infty_iff_deriv.mp dk
  obtain ⟨k₁,k₂⟩ := contDiff_infty_iff_deriv.mp dl
  have h := he.mono fun _ hx => hx.2
  have hr := he.self_of_nhds.1
  constructor
  · have ht := moving P U (h₁ _) (k₁ _) hr de.self_of_nhds h
    rwa [h₀,hR,d₁,zero_smul,add_zero] at ht
  have hf : (fun s => ((R s)ᴴ * step (deriv K s) (deriv L s) (R s)).trace) =ᶠ[𝓝 0]
      (fun s => deriv e s • ((R s)ᴴ * R s).trace) := by
    filter_upwards [h.eventually_nhds,he,de] with t ht hrt het
    exact force_identity hp (hk t) (hl t) (h₁ _) (k₁ _) hrt.1 het ht
  have ht := force_deriv ((h₂.differentiable (by simp) _).hasDerivAt)
    ((k₂.differentiable (by simp) _).hasDerivAt) hr.hasDerivAt
  have hg := ht.unique ((d₂.hasDerivAt.smul
    (dot_deriv (hr.hasDerivAt.star.mul hr.hasDerivAt))).congr_of_eventuallyEq hf)
  change (_ + (R 0)ᴴ * _).trace = _ + deriv (deriv e) 0 • ((R 0)ᴴ * R 0).trace at hg
  simpa only [hR,hm.eq,hj,d₁,zero_smul,zero_add,hn,Complex.real_smul,mul_one] using hg


end EdgeLimit

end Exciton
