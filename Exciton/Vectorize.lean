module

public import Exciton.Cooling

/-! The two-species coefficient matrix and the bottom of the canonical spectrum. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Magnet

open Cold
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A B C D K : Mat I} {V : Mat J} {v : J → ℂ} {r : ℝ}

def flat (C : Mat I) (i : I × I) := C i.1 i.2

omit [Fintype I] [DecidableEq I] in
theorem flat_inj : Function.Injective (flat (I := I)) := by
  intro A B h
  ext i j
  exact congrFun h (i,j)

omit [Fintype I] [DecidableEq I] in
@[simp] theorem flat_zero : flat (0 : Mat I) = 0 := rfl

omit [Fintype I] [DecidableEq I] in
@[simp] theorem flat_sub (A B : Mat I) : flat (A - B) = flat A - flat B := rfl

omit [Fintype I] [DecidableEq I] in
@[simp] theorem flat_add (A B : Mat I) : flat (A + B) = flat A + flat B := rfl

omit [Fintype I] [DecidableEq I] in
@[simp] theorem flat_smul (A : Mat I) (r : ℝ) : flat (r • A) = r • flat A := rfl

omit [Fintype I] [DecidableEq I] in
@[simp] theorem flat_neg (A : Mat I) : flat (-A) = -flat A := rfl

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
@[simp] theorem flat_sum (f : J → Mat I) : flat (∑ i, f i) = ∑ i, flat (f i) := by
  ext; simp only [flat,Matrix.sum_apply,Finset.sum_apply]

omit [DecidableEq I] in
theorem flat_cross (A B C : Mat I) : cross A B *ᵥ flat C = flat (A * C * Bᴴ) := by
  funext ⟨i,j⟩
  simp only [cross,flat,mulVec,dotProduct,Fintype.sum_prod_type,kroneckerMap_apply,bar_apply,
    Matrix.mul_apply,conjTranspose_apply,Complex.star_def,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq I] in
theorem flat_product (A B : Mat I) : star (flat A) ⬝ᵥ flat B = (Aᴴ * B).trace := by
  simp only [flat,dotProduct,Fintype.sum_prod_type,Pi.star_apply,trace,diag_apply,
    Matrix.mul_apply,conjTranspose_apply]
  rw [sum_comm]

theorem lowest_psd [Nonempty J] (h : V.IsHermitian) :
    (V - bottom h • (1:Mat J)).PosSemidef := by
  let U := h.eigenvectorUnitary.val
  have hu : U * Uᴴ = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  let d := fun i => (h.eigenvalues i:ℂ)
  let b := fun _ : J => (bottom h:ℂ)
  have he : V = U * diagonal d * Uᴴ := h.spectral_theorem
  have ht : bottom h • (1:Mat J) = U * diagonal b * Uᴴ := by
    have hd : diagonal b = bottom h • (1:Mat J) := by
      ext i j
      by_cases hij : i = j <;> simp [hij,b,Complex.real_smul]
    rw [hd,Matrix.mul_smul,Matrix.smul_mul,mul_one,hu]
  rw [ht,he,← Matrix.sub_mul,← Matrix.mul_sub,diagonal_sub]
  refine (posSemidef_diagonal_iff.mpr fun i => ?_).mul_mul_conjTranspose_same _
  simpa [b,d,Complex.nonneg_iff] using (lowest h).2 i

theorem lowest_null [Nonempty J] (h : V.IsHermitian) (x : J → ℂ)
    (hx : star x ⬝ᵥ ((V - bottom h • (1:Mat J)) *ᵥ x) ≤ 0) :
    V *ᵥ x = bottom h • x := by
  have hp := lowest_psd h
  have he := hp.dotProduct_mulVec_zero_iff.mp
    (le_antisymm hx (hp.dotProduct_mulVec_nonneg x))
  rwa [sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at he

end Magnet

end Exciton
