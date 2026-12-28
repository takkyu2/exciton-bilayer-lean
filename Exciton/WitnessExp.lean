module

public import Exciton.SignalSpectrum

/-! Scalar action of the exponential along an arbitrary eigenvector. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Cascade

open Cold Magnet Virtual Circuit Defect Thermal Embed Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {I T ι : Type} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
    [Fintype ι] [DecidableEq ι] {n d L : ℕ} {G : Links T ι}
    {A B X : Mat I} {M Q : Fin n → Mat I}

variable {V : (T → ℂ) → Mat I} {p : Fin n × T} {S : Finset (Fin n × T)}

variable {Q₀ : T → Mat I}

theorem exp_vec {x : I → ℂ} {r : ℝ} (ha : A *ᵥ x = r • x) :
    exp A *ᵥ x = Real.exp r • x := by
  let R : Mat I := Matrix.of fun i _ => x i
  have ht : Through R A (r • (1:Mat I)) := by
    rw [Through,Matrix.mul_smul,Matrix.mul_one]
    ext i j
    rw [Matrix.mul_apply]
    exact congrFun ha i
  have hs := ht.exp
  rw [Through,exp_real_one,Matrix.mul_smul,Matrix.mul_one] at hs
  funext i
  exact congrArg (fun B => B i i) hs

theorem normalized_vec {x : I → ℂ} {r : ℝ} (ha : A *ᵥ x = r • x) (τ e : ℝ) :
    (Real.exp (τ * e) • exp ((-τ) • A)) *ᵥ x = Real.exp (τ*(e-r)) • x := by
  have he : ((-τ) • A) *ᵥ x = (-τ*r) • x := by rw [Matrix.smul_mulVec,ha,smul_smul]
  rw [Matrix.smul_mulVec,exp_vec he,smul_smul,← Real.exp_add]
  congr 2
  ring

end Cascade

end Exciton
