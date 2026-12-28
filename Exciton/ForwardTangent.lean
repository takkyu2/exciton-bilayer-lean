module

public import Exciton.GroundTangent

/-! The sum and difference of tangents solve the left and right drift equations. -/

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

def centeredDrift (D : Mat I) (c : ℝ) := D - (c/2) • (1:Mat I)

omit [Fintype I] in
theorem center_self (hd : D.IsHermitian) (c : ℝ) :
    (centeredDrift D c).IsHermitian := hd.sub (isHermitian_one.smul (star_trivial _))

theorem center_loss (hp : ∀ x, (P x).IsHermitian) (hd : D.IsHermitian)
    (U c : ℝ) (A : Mat I) :
    Virtual.loss (centeredDrift D c) (centeredDrift D c) P P U A =
      applyH P U D D A - c • A := by
  rw [Virtual.loss_apply,(center_self hd c).eq,centeredDrift,applyH]
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,
    fun x => (hp x).eq]
  have hs : c • A = (c/2) • A + (c/2) • A := by rw [← add_smul,add_halves]
  rw [hs]
  abel

omit [DecidableEq I] in
theorem self_loss (hp : ∀ x, (P x).IsHermitian) (hd : D.IsHermitian)
    (U : ℝ) (V W : Mat I) :
    (Vᴴ * Virtual.loss D D P P U W).trace = ((Virtual.loss D D P P U V)ᴴ * W).trace := by
  have he (A : Mat I) : Virtual.loss D D P P U A = applyH P U D D A := by
    simp only [Virtual.loss_apply,hd.eq,fun x => (hp x).eq,applyH]
  rw [he,he,apply_exchange,apply_adj hd hd hp]

theorem Tangent.forward (h : Tangent P U c D M T T J a A)
    (k : Tangent P U c D M T (-T) J b B)
    (hp : ∀ x, (P x).IsHermitian) (hd : D.IsHermitian) :
    let H := Virtual.loss (centeredDrift D c) (centeredDrift D c) P P U
    H (-(A+B)) = (T+T) * M ∧ H (B-A) = M * (T+T) := by
  intro H
  have he : H A = -(step T T M) := by
    unfold H
    rw [center_loss hp hd,← h.motion]
    abel
  have hf : H B = -(step T (-T) M) := by
    unfold H
    rw [center_loss hp hd,← k.motion]
    abel
  simp only [map_neg,map_add,map_sub,he,hf,step,Matrix.mul_neg,Matrix.add_mul,Matrix.mul_add]
  constructor <;> abel


end EdgeLimit

end Exciton
