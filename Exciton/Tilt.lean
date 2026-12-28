module

public import Exciton.Bounds

/-! Nonunitary diagonal similarity and its exact effect on every fermionic hop. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

open NormedSpace
variable {I : Type} [Fintype I] [DecidableEq I]

def tilt (u : I → ℝ) : (Mat I)ˣ where
  val := diagonal (fun i => (Real.exp (u i) : ℂ))
  inv := diagonal (fun i => (Real.exp (-u i) : ℂ))
  val_inv := by
    rw [diagonal_mul_diagonal]
    ext i j
    simp [diagonal_apply,Matrix.one_apply,← Complex.exp_add]
  inv_val := by
    rw [diagonal_mul_diagonal]
    ext i j
    simp [diagonal_apply,Matrix.one_apply,← Complex.exp_add]

def shifted (u : I → ℝ) (M : Mat I) : Mat I :=
  ↑(tilt u) * M * ↑(tilt u)⁻¹

theorem shifted_apply (u : I → ℝ) (M : Mat I) (i j : I) :
    shifted u M i j = (Real.exp (u i - u j) : ℂ) * M i j := by
  change (diagonal (fun i => (Real.exp (u i) : ℂ)) * M *
    diagonal (fun i => (Real.exp (-u i) : ℂ))) i j = _
  rw [mul_diagonal,diagonal_mul,sub_eq_add_neg,Real.exp_add,Complex.ofReal_mul]
  ring

theorem shifted_trace (u : I → ℝ) (M N : Mat I) :
    (exp (shifted u M) * shifted u N).trace = (exp M * N).trace := by
  rw [shifted,shifted,Matrix.exp_units_conj]
  simp only [← Matrix.mul_assoc,Matrix.mul_assoc _ (↑(tilt u)⁻¹ : Mat I) (↑(tilt u) : Mat I),
    Units.inv_mul,mul_one]
  rw [trace_mul_cycle]
  simp only [← Matrix.mul_assoc,Units.inv_mul,one_mul]

/-- A real diagonal gauge changes the Hermitian part by this linear map. -/
def loss (u : I → ℝ) : Mat I →ₗ[ℂ] Mat I where
  toFun M := Matrix.of fun i j => ((Real.cosh (u i - u j) - 1 : ℝ) : ℂ) * M i j
  map_add' M N := by ext; simp [mul_add]
  map_smul' c M := by ext; simp [mul_left_comm]

omit [Fintype I] [DecidableEq I] in
theorem loss_apply (u : I → ℝ) (M : Mat I) (i j : I) :
    loss u M i j = ((Real.cosh (u i - u j) - 1 : ℝ) : ℂ) * M i j := rfl

omit [Fintype I] [DecidableEq I] in
theorem loss_real (u : I → ℝ) (r : ℝ) (M : Mat I) :
    loss u (r • M) = r • loss u M := by
  simp only [← Complex.coe_smul,map_smul]

omit [Fintype I] [DecidableEq I] in
theorem loss_adj (u : I → ℝ) (M : Mat I) : loss u Mᴴ = (loss u M)ᴴ := by
  ext i j
  rw [loss_apply,conjTranspose_apply,conjTranspose_apply,loss_apply,
    ← neg_sub (u i) (u j),Real.cosh_neg]
  rw [star_mul', show ∀ a : ℝ, star (a:ℂ) = (a:ℂ) by intro a; simp]

omit [Fintype I] in
@[simp] theorem loss_one (u : I → ℝ) : loss u (1 : Mat I) = 0 := by
  ext i j
  by_cases h : i = j <;> simp [loss_apply,h]

theorem shifted_symm (u : I → ℝ) {M : Mat I} (hm : M.IsHermitian) :
    symmPart (shifted u M) = M + loss u M := by
  ext i j
  have he : star (M j i) = M i j := congrArg (fun N => N i j) hm.eq
  simp only [symmPart,Matrix.add_apply,Matrix.smul_apply,conjTranspose_apply,
    shifted_apply,star_mul',show ∀ a : ℝ, star (a:ℂ) = (a:ℂ) by intro a; simp,he,loss_apply,Real.cosh_eq,neg_sub,
    Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_add,
    Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

omit [Fintype I] [DecidableEq I] in
theorem loss_hermitian (u : I → ℝ) {M : Mat I} (hm : M.IsHermitian) :
    (loss u M).IsHermitian := by rw [IsHermitian,← loss_adj,hm.eq]

variable {X : Type} [Fintype X] [DecidableEq X]

def potential (m : ℕ) (u : X → ℝ) (s : Sector X m) : ℝ := ∑ x ∈ s.1.val, u x

theorem potential_jump {m : ℕ} (u : X → ℝ) {x y : X} {s r : Sector X m}
    (h : O m x y s.1 r.1 ≠ 0) : potential m u s - potential m u r = u x - u y := by
  obtain ⟨hx,hy,he⟩ := singleHop_support h
  rw [potential,potential,he,sum_insert hy,← add_sum_erase _ _ hx]
  ring

theorem shifted_hop (m : ℕ) (u : X → ℝ) (x y : X) (N : Mat (Fixed X m)) :
    shifted (potential m u) (O m x y ⊗ₖ N) =
      (Real.exp (u x - u y) : ℂ) • (O m x y ⊗ₖ N) := by
  ext i j
  simp only [shifted_apply,kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases h : O m x y i.1 j.1 = 0
  · rw [h,zero_mul,mul_zero,mul_zero]
  · rw [potential_jump u h]

theorem loss_hop (m : ℕ) (u : X → ℝ) (x y : X) (N : Mat (Fixed X m)) :
    loss (potential m u) (O m x y ⊗ₖ N) =
      ((Real.cosh (u x - u y) - 1 : ℝ) : ℂ) • (O m x y ⊗ₖ N) := by
  ext i j
  simp only [loss_apply,kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases h : O m x y i.1 j.1 = 0
  · rw [h,zero_mul,mul_zero,mul_zero]
  · rw [potential_jump u h]

omit [Fintype X] in
theorem loss_other (m : ℕ) (u : X → ℝ) (N : Mat (Fixed X m)) :
    loss (potential m u) (1 ⊗ₖ N) = 0 := by
  ext i j
  by_cases h : i.1 = j.1 <;> simp [loss_apply,kroneckerMap_apply,Matrix.one_apply,h,potential]

end Exciton
