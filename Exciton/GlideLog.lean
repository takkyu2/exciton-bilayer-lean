module

public import Exciton.Model

/-! A single analytic logarithm anchored at the center of a zero-free disk. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Glide

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

theorem log_disk (hr : 0 < r) (hd : DifferentiableOn ℂ f (ball 0 r))
    (hn : ∀ z ∈ ball (0:ℂ) r, f z ≠ 0) (hf : f 0 = 1) :
    ∃ L : ℂ → ℂ, L 0 = 0 ∧ DifferentiableOn ℂ L (ball 0 r) ∧
      ∀ z ∈ ball (0:ℂ) r, Complex.exp (L z) = f z := by
  have ht : DifferentiableOn ℂ (fun z => deriv f z / f z) (ball 0 r) :=
    (hd.deriv isOpen_ball).div hd hn
  obtain ⟨G,hG⟩ := ht.isExactOn_ball
  let L z := G z - G 0
  have h₀ : L 0 = 0 := sub_self _
  have hL (z : ℂ) (hz : z ∈ ball (0:ℂ) r) :
      HasDerivAt L (deriv f z / f z) z := (hG z hz).sub_const _
  let p z := Complex.exp (L z) / f z
  have hp (z : ℂ) (hz : z ∈ ball (0:ℂ) r) : HasDerivAt p 0 z := by
    have hh := (hL z hz).cexp.div
      (hd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt (hn z hz)
    convert hh using 1
    field_simp [hn z hz]
    ring
  refine ⟨L,h₀,fun z hz => (hL z hz).differentiableAt.differentiableWithinAt,?_⟩
  intro z hz
  have hh := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0:ℂ) r).isPreconnected
    (f:=p) (fun z hz => (hp z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hp z hz).deriv) hz (mem_ball_self hr)
  simpa [p,h₀,hf,div_eq_one_iff_eq (hn z hz)] using hh

end Glide

end Exciton
