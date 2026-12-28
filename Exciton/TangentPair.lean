module

public import Exciton.ForwardTangent

/-! Cancellation of diamagnetic parts and reduction of the remaining Hessian to one drift. -/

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

omit [DecidableEq I] in
theorem cross_terms (hp : ∀ x, (P x).IsHermitian) (hd : D.IsHermitian)
    (hm : M.IsHermitian) (ht : T.IsHermitian)
    (hw : Virtual.loss D D P P U W = (T+T)*M)
    (hv : Virtual.loss D D P P U V = M*(T+T)) :
    (Vᴴ * (T*M)).trace = (M * (W*T)).trace ∧
      (M * (T*V)).trace = (M * (T*Wᴴ)).trace := by
  have h₁ := self_loss hp hd U V W
  have h₂ := self_loss hp hd U W V
  rw [hw,hv,conjTranspose_mul,hm.eq,conjTranspose_add,ht.eq,
    Matrix.mul_assoc,trace_mul_comm (T+T),Matrix.mul_assoc] at h₁
  rw [hw,hv,conjTranspose_mul,hm.eq,conjTranspose_add,ht.eq,
    ← Matrix.mul_assoc,trace_mul_comm (Wᴴ * M),← Matrix.mul_assoc,
    trace_mul_comm ((T+T)*Wᴴ)] at h₂
  simp only [Matrix.mul_add,Matrix.add_mul,trace_add,Matrix.mul_assoc] at h₁ h₂
  exact ⟨by linear_combination h₁ / 2, by linear_combination -h₂ / 2⟩

theorem Tangent.receipt (h : Tangent P U c D M T T J a A)
    (k : Tangent P U c D M T (-T) J b B)
    (hp : ∀ x, (P x).IsHermitian) (hd : D.IsHermitian)
    (hm : M.IsHermitian) (ht : T.IsHermitian) :
    ((b-a:ℝ):ℂ) = pairing M (T+T) (-(A+B)) := by
  obtain ⟨hw,hv⟩ := h.forward k hp hd
  obtain ⟨h₁,h₂⟩ := cross_terms hp (center_self hd c) hm ht hw hv
  rw [Complex.ofReal_sub,← h.second,← k.second,pairing,conjTranspose_add,ht.eq]
  simp only [step,conjTranspose_add,conjTranspose_neg,conjTranspose_sub,Matrix.mul_add,
    Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_neg,Matrix.neg_mul,
    trace_add,trace_sub,trace_neg] at h₁ h₂ ⊢
  rw [trace_mul_comm Bᴴ (M*T),trace_mul_comm Aᴴ (M*T),Matrix.mul_assoc,Matrix.mul_assoc]
  linear_combination h₁ + h₂


end EdgeLimit

end Exciton
