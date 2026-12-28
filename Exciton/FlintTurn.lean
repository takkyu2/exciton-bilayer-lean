module

public import Exciton.HelixLens
public import Exciton.EchoLine

/-! Diagonal cell rotations on physical Fock and auxiliary matrix spaces. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton.Flint
set_option backward.isDefEq.respectTransparency false

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion Layout Defect Desk
open scoped ComplexOrder ComplexConjugate Kronecker MatrixOrder
variable {X Y : Type}

def rotate (u : X → ℝ) : Mat X →ₗ[ℂ] Mat X where
  toFun M := of fun i j => Virtual.phase (u j-u i) * M i j
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

variable (u : X → ℝ) (A B : Mat X) (v : Y → ℝ)

theorem entry (i j : X) : rotate u A i j = Virtual.phase (u j-u i) * A i j := rfl

@[simp] theorem phase_zero : Virtual.phase 0 = 1 := by simp [Virtual.phase]

theorem compose (x y : ℝ) : Virtual.phase x * Virtual.phase y = Virtual.phase (x+y) := by
  simp only [Virtual.phase,← Complex.exp_add,Complex.ofReal_add,add_mul]

theorem coefficient (x : ℝ) : rotate u (x • A) = x • rotate u A := by
  simp only [← Complex.coe_smul,map_smul]

theorem times [Fintype X] : rotate u (A*B) = rotate u A * rotate u B := by
  ext i j
  simp only [entry,Matrix.mul_apply,Finset.mul_sum]
  exact sum_congr rfl fun k _ => by rw [mul_mul_mul_comm,compose]; congr 3; ring

theorem scalar {A : Mat X} {t : ℝ} (h : ∀ i j, A i j ≠ 0 → u j-u i = t) :
    rotate u A = Virtual.phase t • A := by
  ext i j
  by_cases he : A i j = 0
  · simp [entry,he]
  simp [entry,h i j he]

theorem steady {A : Mat X} (h : ∀ i j, A i j ≠ 0 → u i = u j) : rotate u A = A := by
  simpa using scalar u (t:=0) (A:=A) (fun i j hj => sub_eq_zero.mpr (h i j hj).symm)

@[simp] theorem one [DecidableEq X] : rotate u 1 = 1 := by
  apply steady
  intro i j h
  by_contra e
  by_cases he : i = j
  · exact e (congrArg u he)
  simp [he] at h

@[simp] theorem diag [DecidableEq X] (v : X → ℂ) : rotate u (diagonal v) = diagonal v := by
  apply steady
  intro i j h
  by_contra e
  by_cases he : i = j
  · exact e (congrArg u he)
  simp [he] at h

theorem adjoint : rotate u Aᴴ = (rotate u A)ᴴ := by
  ext i j
  simp only [entry,conjTranspose_apply,star_mul',Virtual.phase,Complex.star_def,
    ← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,← neg_mul,
    ← Complex.ofReal_neg,neg_sub]

@[simp] theorem trace_eq [Fintype X] : (rotate u A).trace = A.trace := by
  simp [Matrix.trace,entry]

def pair (u : X → ℝ) (v : Y → ℝ) (z : X × Y) := u z.1 + v z.2

theorem crossed (B : Mat Y) :
    rotate (pair u v) (A ⊗ₖ B) = rotate u A ⊗ₖ rotate v B := by
  ext i j
  simp only [entry,kroneckerMap_apply,pair]
  rw [mul_mul_mul_comm,compose]
  congr 2
  ring

open scoped Matrix.Norms.Operator in
theorem heating [Fintype X] [DecidableEq X] : rotate u (exp A) = exp (rotate u A) := by
  let L : Mat X →ₐ[ℂ] Mat X := AlgHom.ofLinearMap (rotate u) (one u) (fun A B => times u A B)
  exact map_exp L (LinearMap.continuous_of_finiteDimensional L.toLinearMap) A

end Exciton.Flint
