module

public import Exciton.ForwardTangent

/-! Equality in the current identity forces an infinitesimal similarity. -/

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
open Virtual
variable {A G V : Mat I} {a b : ℝ}

def leak (P : X → Mat I) (M V : Mat I) :=
  ∑ x, (M * (Virtual.jump P P V x * M * (Virtual.jump P P V x)ᴴ)).trace

theorem leak_pos (hm : M.PosDef) (hne : ∃ x, Virtual.jump P P V x ≠ 0) :
    0 < leak P M V := by
  obtain ⟨x,hx⟩ := hne
  have hp (i) := hm.posSemidef.mul_mul_conjTranspose_same (Virtual.jump P P V i)
  refine sum_pos' (fun i _ => positive_trace hm.posSemidef (hp i)) ⟨x,mem_univ _,?_⟩
  exact trace_strict hm (hp x) (sandwich_ne hm hx)

theorem no_leak (hm : M.PosDef) (hu : 0 < U) (hz : U • leak P M V = (0:ℂ)) (x : X) :
    P x * V = V * P x := by
  by_contra h
  have hl := leak_pos (P:=P) hm ⟨x,sub_ne_zero.mpr h⟩
  apply (mul_pos (show (0:ℂ) < U by exact_mod_cast hu) hl).ne'
  rwa [Complex.real_smul] at hz

omit [DecidableEq I] in
theorem cost_vanish (hr : Rest D P U M) (hv : ∀ x, P x * V = V * P x) :
    Virtual.loss D D P P U (V*M) = (D * V - V * D) * M := by
  have he := congrArg (V * ·) hr.equilibrium
  simp only [Virtual.loss_apply,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_sum,
    Matrix.mul_assoc,Matrix.mul_zero] at he
  simp only [Virtual.loss_apply,Matrix.sub_mul,Matrix.mul_assoc]
  have hs (x) : P x * (V * (M * (P x)ᴴ)) = V * (P x * (M * (P x)ᴴ)) := by
    rw [← Matrix.mul_assoc,hv,Matrix.mul_assoc]
  simp only [hs]
  rw [← sub_eq_zero.mp he]
  abel

theorem commute_drift (hr : Rest D P U M) (hv : ∀ x, P x * V = V * P x)
    (he : Virtual.loss D D P P U (V*M) = T*M) :
    D * V - V * D = T := by
  rw [cost_vanish hr hv] at he
  exact hr.positive.isUnit.mul_left_inj.mp he


end EdgeLimit

end Exciton
