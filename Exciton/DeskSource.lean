module

public import Exciton.DeskSign
public import Exciton.DeskTilt
public import Exciton.GlideSelect

/-! The normalized variable at the measurement cut, including an arbitrary source diagonal. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Desk

open Cold Embed
open scoped ComplexOrder ComplexConjugate Kronecker MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {a b i j : I}
    {A B : (i : I) → Mat (X i)}

open Coupled
variable {m : ℕ}
open Magnet Glide
variable {n : ℕ} {f : I → ℝ} {H K : Mat I} {q R x : ℝ} {z : ℂ}

def reading (f : I → ℝ) (q R : ℝ) (H : Mat I) (z : ℂ) :=
  ∑ i, Complex.exp (((f i:ℂ)-q)*(z/R)) * H i i

omit [DecidableEq I] in
theorem reading_smooth (f : I → ℝ) (q R : ℝ) (H : Mat I) :
    Differentiable ℂ (reading f q R H) := by
  unfold reading
  fun_prop

omit [DecidableEq I] in
@[simp] theorem reading_zero (f : I → ℝ) (q R : ℝ) (H : Mat I) :
    reading f q R H 0 = H.trace := by simp [reading,trace]

theorem reading_sample (u : (i : I) → X i → ℝ) (P : ∀ i, ℂ → Mat (X i))
    (θ : I → ℂ) (H : Mat (Word X)) (q R : ℝ) (z : ℂ) :
    Complex.exp (-(q*(z/(R:ℂ)))) * matrixSample u P 0 (-(z/(R:ℂ))*Complex.I) θ H =
    reading (fun σ : Word X => ∑ i, u i (σ i)) q R (tensor (fun i => P i (θ i)) * H) z := by
  let t := -(z/(R:ℂ))*Complex.I
  have ht : t*Complex.I = z/R := by
    rw [show t = _ from rfl,mul_assoc,Complex.I_mul_I,mul_neg_one,neg_neg]
  have he : tensor (cutTag u P t θ) =
      tensor (numberTag u t) * tensor (fun i => P i (θ i)) := by rw [tensor_mul]; rfl
  have hh := selector_tensor u q t
  rw [mul_assoc,ht] at hh
  change Complex.exp (-(q*(z/(R:ℂ)))) * matrixSample u P 0 t θ H = _
  rw [matrixSample,Complex.ofReal_zero,zero_mul,zero_mul,neg_zero,Complex.exp_zero,one_mul,he,
    Matrix.mul_assoc,← smul_eq_mul,← trace_smul,← Matrix.smul_mul,← hh]
  simp only [selector,trace,diag_apply,diagonal_mul,reading,mul_assoc _ t,ht]

end Desk

end Exciton
