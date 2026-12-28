module

public import Exciton.Torus

/-! A finite set of phases can put a fixed energy in a band. No eigenvalue labeling or differentiable choice is needed. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
open Weak

open Polynomial
variable {J : Type} [Fintype J] [DecidableEq J]

def pencil (W R : Mat J) : Matrix J J ℂ[X] :=
  Matrix.of fun i j => X^2 * C (W i j) + X * C (R i j) + C (Wᴴ i j)

theorem pencil_eval (W R : Mat J) (u : ℂ) :
    eval u (pencil W R).det = (u^2 • W + u • R + Wᴴ).det := by
  rw [← coe_evalRingHom,RingHom.map_det]
  congr 1
  ext i j
  simp [pencil,RingHom.mapMatrix_apply]
  ring

theorem pencil_ne {W : Mat J} (hw : W.det ≠ 0) (R : Mat J) :
    (pencil W R).det ≠ 0 := by
  intro he
  have h := pencil_eval W R 0
  simp [he,det_conjTranspose] at h
  exact hw (by simpa using congrArg (starRingEnd ℂ) h.symm)

theorem pencil_degree (W R : Mat J) :
    (pencil W R).det.natDegree ≤ 2 * Fintype.card J := by
  rw [det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply (natDegree_smul_le ..).trans
  apply (natDegree_prod_le ..).trans
  calc
    _ ≤ ∑ _ : J, 2 := by
      apply sum_le_sum
      intro i _
      rw [pencil,Matrix.of_apply]
      apply natDegree_add_le_of_degree_le _ (by simp)
      apply natDegree_add_le_of_degree_le <;> apply natDegree_mul_le.trans <;> simp
    _ = _ := by simp [Nat.mul_comm]

theorem pencil_roots {W : Mat J} (hw : W.det ≠ 0) (R : Mat J) :
    ∃ T : Finset ℂ, T.card ≤ 2 * Fintype.card J ∧ ∀ u : ℂ, ‖u‖ = 1 →
      (u • W + conj u • Wᴴ + R).det = 0 → u ∈ T := by
  refine ⟨(pencil W R).det.roots.toFinset,
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (pencil_degree W R)),?_⟩
  intro u hu hd
  rw [Multiset.mem_toFinset,mem_roots (pencil_ne hw R),IsRoot.def,pencil_eval]
  have he : u * conj u = 1 := by simp [Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]
  have h : u^2 • W + u • R + Wᴴ = u • (u • W + conj u • Wᴴ + R) := by
    rw [smul_add,smul_add,smul_smul,smul_smul,he,one_smul,pow_two]
    abel
  rw [h,Matrix.det_smul,hd,mul_zero]

end Torus
end Exciton
