module

public import Exciton.LocalPair

/-! The rectangular equation for virtual charge transfer and its exact sum-of-squares identity. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J X : Type} [Fintype I] [Fintype J] [Fintype X]
  {K N : Mat I} {L M : Mat J} {D : X → Mat I} {F : X → Mat J}
  {A B T : Matrix I J ℂ} {U : ℝ}


def loss (K : Mat I) (L : Mat J) (D : X → Mat I) (F : X → Mat J) (U : ℝ) :
    Matrix I J ℂ →ₗ[ℂ] Matrix I J ℂ where
  toFun B := K*B + B*Lᴴ - U • (∑ x, D x * B * (F x)ᴴ)
  map_add' R S := by
    simp only [Matrix.mul_add,Matrix.add_mul,sum_add_distrib,smul_add]
    abel
  map_smul' z R := by
    simp only [Matrix.mul_smul,Matrix.smul_mul,← Finset.smul_sum]
    rw [smul_comm U,smul_sub,smul_add]
    rfl

theorem loss_apply (K : Mat I) (L : Mat J) (D : X → Mat I) (F : X → Mat J)
    (U : ℝ) (B : Matrix I J ℂ) :
    loss K L D F U B = K*B + B*Lᴴ - U • (∑ x, D x * B * (F x)ᴴ) := rfl

theorem loss_adj (K : Mat I) (L : Mat J) (D : X → Mat I) (F : X → Mat J)
    (U : ℝ) (B : Matrix I J ℂ) :
    (loss K L D F U B)ᴴ = loss L K F D U Bᴴ := by
  simp only [loss_apply,conjTranspose_sub,conjTranspose_add,conjTranspose_mul,
    conjTranspose_smul,conjTranspose_conjTranspose,star_trivial,conjTranspose_sum,Matrix.mul_assoc]
  rw [add_comm]

def jump (D : X → Mat I) (F : X → Mat J) (A : Matrix I J ℂ) (x : X) := D x * A - A * F x

theorem product_law (hm : M.IsHermitian) (K : Mat I) (L : Mat J) (D : X → Mat I)
    (F : X → Mat J) (U : ℝ) (A : Matrix I J ℂ) :
    loss K L D F U (A*M) * Aᴴ + A * (loss K L D F U (A*M))ᴴ =
      loss K K D D U (A*M*Aᴴ) + A * loss L L F F U M * Aᴴ +
        U • (∑ x, jump D F A x * M * (jump D F A x)ᴴ) := by
  rw [loss_adj,conjTranspose_mul,hm.eq]
  simp only [loss_apply,jump,conjTranspose_sub,conjTranspose_mul,Matrix.mul_sub,
    Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.sum_mul,Matrix.mul_sum,Matrix.mul_assoc,sum_sub_distrib,smul_sub]
  abel

theorem trace_loss (hn : loss Kᴴ Kᴴ (fun x => (D x)ᴴ) (fun x => (D x)ᴴ) U N = 0)
    (R : Mat I) : (N * loss K K D D U R).trace = 0 := by
  have he := congrArg (fun Q => (Q * R).trace) hn
  simp only [Matrix.zero_mul,trace_zero,loss_apply,conjTranspose_conjTranspose,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.sum_mul,Matrix.mul_sum,trace_sub,trace_add,trace_smul,
    trace_sum,Matrix.mul_assoc] at he ⊢
  rw [add_comm,← he]
  congr 2
  · rw [← Matrix.mul_assoc,trace_mul_comm (N*R)]
  congr 1
  funext i
  rw [← Matrix.mul_assoc (D i),← Matrix.mul_assoc,trace_mul_comm]


end Virtual

end Exciton
