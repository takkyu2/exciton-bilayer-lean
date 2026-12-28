module

public import Exciton.CurrentIdentity
public import Exciton.UnitState

/-! Differentiating the full two-sector eigenvalue equation. -/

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

def applyH (P : X → Mat I) (U : ℝ) (K L R : Mat I) :=
  K * R + R * L - U • (∑ x, P x * R * P x)

def step (K L R : Mat I) := K * R + R * L

omit [DecidableEq I] in
theorem apply_exchange (P : X → Mat I) (U : ℝ) (K L M V : Mat I) :
    (M * applyH P U K L V).trace = (applyH P U L K M * V).trace := by
  simp only [applyH,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc,
    trace_add,trace_sub,trace_smul,trace_sum]
  rw [add_comm,← Matrix.mul_assoc,trace_mul_comm (M * V)]
  congr 2
  refine sum_congr rfl fun x _ => ?_
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc]

omit [DecidableEq I] in
theorem apply_adj (hk : T.IsHermitian) (hl : F.IsHermitian) (hp : ∀ x, (P x).IsHermitian)
    (U : ℝ) (M : Mat I) :
    (applyH P U T F M)ᴴ = applyH P U F T Mᴴ := by
  simp only [applyH,conjTranspose_sub,conjTranspose_add,conjTranspose_smul,
    conjTranspose_sum,conjTranspose_mul,star_trivial,hk.eq,hl.eq,fun x => (hp x).eq,
    Matrix.mul_assoc]
  rw [add_comm]

theorem apply_deriv (P : X → Mat I) (U : ℝ)
    (hk : HasDerivAt K T t) (hl : HasDerivAt L F t) (hr : HasDerivAt R W t) :
    HasDerivAt (fun s => applyH P U (K s) (L s) (R s))
      (applyH P U (K t) (L t) W + step T F (R t)) t := by
  have hd := ((hk.mul hr).add (hr.mul hl)).sub ((HasDerivAt.fun_sum
    (u:=univ) fun x _ => (hr.const_mul (P x)).mul_const (P x)).const_smul U)
  convert hd using 1 <;> try rfl
  unfold applyH step
  abel

theorem moving (P : X → Mat I) (U : ℝ)
    (hk : DifferentiableAt ℝ K t) (hl : DifferentiableAt ℝ L t) (hr : DifferentiableAt ℝ R t)
    (he : DifferentiableAt ℝ e t)
    (h : ∀ᶠ s in 𝓝 t, applyH P U (K s) (L s) (R s) = e s • R s) :
    applyH P U (K t) (L t) (deriv R t) + step (deriv K t) (deriv L t) (R t) =
      e t • deriv R t + deriv e t • R t :=
  (apply_deriv P U hk.hasDerivAt hl.hasDerivAt hr.hasDerivAt).unique
    ((he.hasDerivAt.smul hr.hasDerivAt).congr_of_eventuallyEq h)


end EdgeLimit

end Exciton
