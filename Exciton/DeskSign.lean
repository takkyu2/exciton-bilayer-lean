module

public import Exciton.DeskCut

/-! Real and continuous angular samples at zero number phase. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Desk

open Coupled
open scoped ComplexConjugate ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {H : Mat (Word X)} {n : ℕ} {θ φ : I → ℂ}
    (f : (i : I) → X i → ℝ) (R : ∀ i, ℂ → Mat (X i))

theorem sample_nil (θ : I → ℂ) (H : Mat (Word X)) :
    matrixSample f R 0 0 θ H = (tensor (fun i => R i (θ i)) * H).trace := by
  have he : cutTag f R 0 θ = fun i => R i (θ i) := by
    funext i
    simp [cutTag,numberTag]
  simp [matrixSample,he]

theorem sample_real (hs : ∀ i z, Complex.im z = 0 → (R i z).IsHermitian)
    (ht : ∀ i, (θ i).im = 0) (ha : H.IsHermitian) : (matrixSample f R 0 0 θ H).im = 0 := by
  rw [sample_nil,← Complex.conj_eq_iff_im,← Complex.star_def,← trace_conjTranspose,
    conjTranspose_mul,tensor_adj,ha.eq,trace_mul_comm]
  simp only [(hs _ _ (ht _)).eq]

theorem sample_cont (hc : ∀ i, Continuous (R i)) (H : Mat (Word X)) :
    Continuous fun θ => matrixSample f R 0 0 θ H := by
  have hh : Continuous fun θ : I → ℂ => tensor (fun i => R i (θ i)) := by
    apply continuous_matrix
    intro x y
    simp only [tensor_at]
    fun_prop (disch:=assumption)
  simp only [sample_nil]
  exact (hh.mul_const H).matrix_trace

theorem sample_total (hr : ∀ i, ∑ j, R i (mesh n j) = (n:ℂ) • (1:Mat (X i))) (H : Mat (Word X)) :
    ∑ θ : I → Fin n, matrixSample f R 0 0 (mesh n ∘ θ) H = (n:ℂ)^Fintype.card I * H.trace := by
  rw [sample_sum _ _ hr]
  simp [selector]

end Desk

end Exciton
