module

public import Exciton.KnobPrice
public import Exciton.Gauge

/-! A real gauge acting on the electron and hole factors simultaneously. -/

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

def both (m : ℕ) (u : X → ℝ) (s : Sector X m) :=
  potential m u s + potential m u s.swap

theorem both_jump (u : X → ℝ) {s r : Sector X m} (h : O m x y s.2 r.2 ≠ 0) :
    potential m u s.swap - potential m u r.swap = u x - u y := potential_jump u h

theorem both_shift (m : ℕ) (u : X → ℝ) (x y : X) :
    shifted (both m u) (O m x y ⊗ₖ O m x y) =
      (Real.exp (2*(u x - u y)) : ℂ) • (O m x y ⊗ₖ O m x y) := by
  ext i j
  simp only [shifted_apply,kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases h : O m x y i.1 j.1 = 0
  · simp [h]
  by_cases k : O m x y i.2 j.2 = 0
  · simp [k]
  rw [both,both,add_sub_add_comm,potential_jump u h,both_jump u k,← two_mul]

def stretch (m : ℕ) (u : X → ℝ) : Mat (Sector X m) →ₗ[ℂ] Mat (Sector X m) :=
  LinearMap.id + loss (both m u)

omit [Fintype X] [DecidableEq X] in
theorem stretch_apply (m : ℕ) (u : X → ℝ) (M : Mat (Sector X m)) (i j : Sector X m) :
    stretch m u M i j = (Real.cosh (both m u i - both m u j) : ℂ) * M i j := by
  simp only [stretch,LinearMap.add_apply,LinearMap.id_apply,Matrix.add_apply,loss_apply,Complex.ofReal_sub,
    Complex.ofReal_one]
  ring

theorem stretch_left (m : ℕ) (u : X → ℝ) (x y : X) :
    stretch m u (O m x y ⊗ₖ 1) =
      (Real.cosh (u x - u y):ℂ) • (O m x y ⊗ₖ (1:Mat (Fixed X m))) := by
  ext i j
  rw [stretch_apply]
  by_cases hi : i.2 = j.2
  · by_cases h : O m x y i.1 j.1 = 0
    · simp [kroneckerMap_apply,h]
    have h₂ : potential m u i.swap = potential m u j.swap := by simp [potential,hi]
    rw [both,both,add_sub_add_comm,potential_jump u h,h₂,sub_self,add_zero]
    rfl
  simp [kroneckerMap_apply,hi]

theorem stretch_right (m : ℕ) (u : X → ℝ) (x y : X) :
    stretch m u (1 ⊗ₖ O m x y) =
      (Real.cosh (u x - u y):ℂ) • ((1:Mat (Fixed X m)) ⊗ₖ O m x y) := by
  ext i j
  rw [stretch_apply]
  by_cases hi : i.1 = j.1
  · by_cases h : O m x y i.2 j.2 = 0
    · simp [kroneckerMap_apply,h]
    have h₂ : potential m u i = potential m u j := by simp [potential,hi]
    rw [both,both,add_sub_add_comm,both_jump u h,h₂,sub_self,zero_add]
    rfl
  simp [kroneckerMap_apply,hi]

omit [Fintype X] in
theorem stretch_diag (m : ℕ) (u : X → ℝ) (f : Sector X m → ℂ) :
    stretch m u (diagonal f) = diagonal f := by
  ext i j
  rw [stretch_apply]
  by_cases he : i = j <;> simp [he]

omit [Fintype X] [DecidableEq X] in
theorem stretch_adj (m : ℕ) (u : X → ℝ) (M : Mat (Sector X m)) :
    stretch m u Mᴴ = (stretch m u M)ᴴ := by
  simp only [stretch,LinearMap.add_apply,LinearMap.id_apply,loss_adj,conjTranspose_add]

end SoftTwist

end Exciton
