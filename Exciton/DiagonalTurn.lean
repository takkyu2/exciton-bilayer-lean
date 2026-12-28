module

public import Exciton.DoubleTilt

/-! Unitary change of the two phases on a canonical sector. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace SoftTwist

open scoped ComplexOrder ComplexConjugate Kronecker
open Embed Layout
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {g : Net X E}
    {m : ℕ} {U β : ℝ} {x y : X}

def turn (m : ℕ) (u : X → ℝ) : Mat (Sector X m) →ₗ[ℂ] Mat (Sector X m) where
  toFun M := Matrix.of fun i j => weight 1 (both m u i - both m u j) * M i j
  map_add' M N := by ext; simp [mul_add]
  map_smul' c M := by ext; simp [mul_left_comm]

omit [Fintype X] [DecidableEq X] in
theorem turn_apply (m : ℕ) (u : X → ℝ) (M : Mat (Sector X m)) (i j : Sector X m) :
    turn m u M i j = weight 1 (both m u i - both m u j) * M i j := rfl

theorem turn_left (m : ℕ) (u : X → ℝ) (x y : X) :
    turn m u (O m x y ⊗ₖ 1) =
      weight 1 (u x - u y) • (O m x y ⊗ₖ (1:Mat (Fixed X m))) := by
  ext i j
  rw [turn_apply]
  by_cases hi : i.2 = j.2
  · by_cases h : O m x y i.1 j.1 = 0
    · simp [kroneckerMap_apply,h]
    have h₂ : potential m u i.swap = potential m u j.swap := by simp [potential,hi]
    rw [both,both,add_sub_add_comm,potential_jump u h,h₂,sub_self,add_zero]
    rfl
  simp [kroneckerMap_apply,hi]

theorem turn_right (m : ℕ) (u : X → ℝ) (x y : X) :
    turn m u (1 ⊗ₖ O m x y) =
      weight 1 (u x - u y) • ((1:Mat (Fixed X m)) ⊗ₖ O m x y) := by
  ext i j
  rw [turn_apply]
  by_cases hi : i.1 = j.1
  · by_cases h : O m x y i.2 j.2 = 0
    · simp [kroneckerMap_apply,h]
    have h₂ : potential m u i = potential m u j := by simp [potential,hi]
    rw [both,both,add_sub_add_comm,both_jump u h,h₂,sub_self,zero_add]
    rfl
  simp [kroneckerMap_apply,hi]

omit [Fintype X] in
theorem turn_diag (m : ℕ) (u : X → ℝ) (f : Sector X m → ℂ) :
    turn m u (diagonal f) = diagonal f := by
  ext i j
  rw [turn_apply]
  by_cases he : i = j <;> simp [he,weight]

omit [Fintype X] [DecidableEq X] in
theorem turn_adj (m : ℕ) (u : X → ℝ) (M : Mat (Sector X m)) :
    turn m u Mᴴ = (turn m u M)ᴴ := by
  ext i j
  simp only [turn_apply,conjTranspose_apply,star_mul',Complex.star_def,weight_conj,neg_sub]

theorem step_weight (t s r : ℝ) : weight t (s+r) = weight t s * weight 1 r := by
  simp [weight,add_mul,Complex.exp_add,mul_assoc]

variable {I : Type} [Fintype I] [DecidableEq I]

def diagonalTurn (u : I → ℝ) : (Mat I)ˣ where
  val := diagonal (fun i => weight 1 (u i))
  inv := diagonal (fun i => weight 1 (-u i))
  val_inv := by
    rw [diagonal_mul_diagonal]
    ext i j
    simp [diagonal_apply,Matrix.one_apply,weight,← Complex.exp_add]
  inv_val := by
    rw [diagonal_mul_diagonal]
    ext i j
    simp [diagonal_apply,Matrix.one_apply,weight,← Complex.exp_add]

theorem turn_trace (m : ℕ) (u : X → ℝ) (M : Mat (Sector X m)) :
    (exp (turn m u M)).trace = (exp M).trace := by
  let R := diagonalTurn (both m u)
  have he : turn m u M = ↑R * M * ↑R⁻¹ := by
    ext i j
    change turn m u M i j =
      (diagonal (fun i => weight 1 (both m u i)) * M *
      diagonal (fun i => weight 1 (-both m u i))) i j
    rw [mul_diagonal,diagonal_mul,turn_apply,sub_eq_add_neg,step_weight]
    ring
  rw [he,Matrix.exp_units_conj,trace_mul_cycle]
  simp only [Units.inv_mul,one_mul]


end SoftTwist

end Exciton
