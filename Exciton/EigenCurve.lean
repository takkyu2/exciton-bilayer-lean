module

public import Exciton.GroundBranch

/-! A differentiable eigenmatrix near the gapped origin. -/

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

def recover (M : Mat I) : Mat (I × I) →ₗ[ℝ] Mat I where
  toFun B := Matrix.of fun i j => (B *ᵥ flat M) (i,j)
  map_add' A B := by ext; simp [add_mulVec]
  map_smul' r A := by ext; simp [smul_mulVec]

variable {H : ℝ → Mat (I × I)} {M : Mat I}

theorem eigen_curve [Nonempty I] (h : ∀ x, (H x).IsHermitian)
    (hE : ∀ x, e x = bottom (h x)) (hD : ∀ᶠ x in 𝓝 0, DifferentiableAt ℝ e x)
    (hH : Differentiable ℝ H)
    (hv : H 0 *ᵥ flat M = e 0 • flat M) (hn : star (flat M) ⬝ᵥ flat M = 1)
    (hs : ∀ w, H 0 *ᵥ w = e 0 • w → (star (flat M) ⬝ᵥ w) • flat M = w) :
    ∃ R : ℝ → Mat I, R 0 = M ∧ ∀ᶠ x in 𝓝 0,
      DifferentiableAt ℝ R x ∧ H x *ᵥ flat (R x) = e x • flat (R x) := by
  let f (x : ℝ) := brace (H x) (e x) (flat M)
  let R (x : ℝ) := recover M (Ring.inverse (f x))
  have h₀ := brace_unit (h 0) hv hn hs
  have hd (x) (hx : DifferentiableAt ℝ e x) : DifferentiableAt ℝ f x :=
    ((hH x).sub (hx.smul (differentiableAt_const _))).add_const _
  have hu : ∀ᶠ x in 𝓝 0, IsUnit (f x) :=
    (hd 0 hD.self_of_nhds).continuousAt.eventually (Units.isOpen.mem_nhds h₀)
  refine ⟨R,flat_inj (branch_at h₀ hv hn),?_⟩
  filter_upwards [hD,hu] with x hx hu'
  refine ⟨(recover M).toContinuousLinearMap.differentiableAt.comp x
    ((hd x hx).inverse hu'),?_⟩
  obtain ⟨i,hi⟩ := (lowest (h x)).1
  have he := (h x).mulVec_eigenvectorBasis i
  rw [hi,← hE] at he
  have hz : ((h x).eigenvectorBasis i).ofLp ≠ 0 := by
    intro he'
    apply (h x).eigenvectorBasis.orthonormal.ne_zero i
    ext j
    exact congrFun he' j
  exact branch_eigen hu' he hz


end EdgeLimit

end Exciton
