module

public import Exciton.DeskMesh

/-! Two exact finite averages at a common cut for arbitrary inserted matrices. Positivity or commutation of the insertions is unnecessary. -/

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
variable {m n : ℕ}

def cutTag (f : (i : I) → X i → ℝ) (R : ∀ i, ℂ → Mat (X i))
    (t : ℂ) (θ : I → ℂ) (i : I) := numberTag f t i * R i (θ i)

def matrixSample (f : (i : I) → X i → ℝ) (R : ∀ i, ℂ → Mat (X i))
    (q : ℝ) (t : ℂ) (θ : I → ℂ) (H : Mat (Word X)) :=
  Complex.exp (-(q*t*Complex.I)) * (tensor (cutTag f R t θ) * H).trace

theorem sample_sum (f : (i : I) → X i → ℝ) (R : ∀ i, ℂ → Mat (X i))
    (hr : ∀ i, ∑ j, R i (mesh n j) = (n:ℂ) • (1:Mat (X i)))
    (q : ℝ) (t : ℂ) (H : Mat (Word X)) :
    ∑ θ : I → Fin n, matrixSample f R q t (mesh n ∘ θ) H =
      (n:ℂ)^Fintype.card I * (selector (fun p : Word X => ∑ i, f i (p i)) q t * H).trace := by
  have he : ∑ θ : I → Fin n, tensor (cutTag f R t (mesh n ∘ θ)) =
      (n:ℂ)^Fintype.card I • tensor (numberTag f t) := by
    rw [show (∑ θ : I → Fin n, tensor (cutTag f R t (mesh n ∘ θ))) =
      tensor (fun i => ∑ j, numberTag f t i * R i (mesh n j)) from
        tensor_sums (fun i j => numberTag f t i * R i (mesh n j))]
    simp only [← Finset.mul_sum,hr,Matrix.mul_smul,Matrix.mul_one]
    simpa only [prod_const,card_univ] using tensor_scale (numberTag f t) (fun _ => (n:ℂ))
  rw [selector_tensor]
  simp only [matrixSample,← Finset.mul_sum,← trace_sum,← Finset.sum_mul,he,
    Matrix.smul_mul,trace_smul,smul_eq_mul]
  ring

theorem full_average (f : (i : I) → X i → ℝ) (R : ∀ i, ℂ → Mat (X i))
    (hr : ∀ i, ∑ j, R i (mesh n j) = (n:ℂ) • (1:Mat (X i)))
    (q : ℝ) (hf : ∀ p : Word X, ∃ a : ℤ,
      (a:ℝ) = (∑ i, f i (p i)) - q ∧ a.natAbs < m) (H : Mat (Word X)) :
    ∑ j : Fin m, ∑ θ : I → Fin n, matrixSample f R q (mesh m j) (mesh n ∘ θ) H =
      (n:ℂ)^Fintype.card I * (m:ℂ) * fixedTrace (fun p : Word X => ∑ i, f i (p i)) q H := by
  simp only [sample_sum f R hr,← Finset.mul_sum,selector_sum _ q hf,mul_assoc]

end Desk

end Exciton
