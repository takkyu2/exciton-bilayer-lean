module

public import Exciton.PortSize
public import Exciton.Subspace

/-! Two-site tensor components across the physical canonical ladder. -/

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
open Spread Weak
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {m : ℕ}
    {g : Net X E} {U e : ℝ} {M : Mat (Fixed X m)} {x y z : X} {a b : Fixed X m}
variable {s t : Finset X} {c : Fixed X (m+1)} {σ : X → ℂ}

variable {L : Finset X}
variable {F T : Mat (Finset X)} {v' : Fock X → ℂ}

variable {N : Mat (Fixed X (m+1))} {P' : Mat (Fixed X (m+2))}

def transverse (m : ℕ) (x y : X) := (O m x y ⊗ₖ O m x y) + (O m y x ⊗ₖ O m y x)

def vertical (m : ℕ) (x y : X) := polar m x * polar m y

def mixed (m : ℕ) (x y : X) := pair m x * polar m y + pair m y * polar m x

theorem polar_adj (m : ℕ) (x : X) : (polar m x)ᴴ = polar m x := by
  simp only [polar,relay,conjTranspose_sub,conjTranspose_add,conjTranspose_kronecker,O_adj,
    conjTranspose_one]

theorem vertical_comm (m : ℕ) (x y : X) : vertical m x y = vertical m y x := by
  rw [vertical,vertical,polar_diag,polar_diag,diagonal_mul_diagonal,diagonal_mul_diagonal]
  exact congrArg _ (funext fun i => mul_comm _ _)

theorem polar_at (m : ℕ) (hne : x ≠ y) :
    polar (m+1) x * pair m y = pair m y * polar m x := by
  simp only [polar,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one]
  rw [sub_eq_zero.mp ((relay_step m x x y).trans (ite_eq_right hne))]

theorem polar_change (m : ℕ) (hx : x ∈ L) :
    polar (m+1) x * up m L = up m L * polar m x + pair m x + pair m x := by
  simp only [polar,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one]
  have he := relay_comm m (color L) x x
  rw [color,ite_eq_left hx,one_smul] at he
  rw [up,sub_eq_iff_eq_add.mp he,pair]
  abel

theorem polar_return (m : ℕ) (hx : x ∈ L) :
    (up m L)ᴴ * polar (m+1) x = polar m x * (up m L)ᴴ + (pair m x)ᴴ + (pair m x)ᴴ := by
  simpa only [conjTranspose_mul,conjTranspose_add,polar_adj] using
    congrArg Matrix.conjTranspose (polar_change m hx)

theorem pair_turn (m : ℕ) (hx : x ∈ L) :
    (up m L)ᴴ * pair m x = source m L x - polar m x := by
  have he := source_comm m L x
  rw [show color L x = 1 by simp [color,hx],one_smul] at he
  rw [sub_eq_iff_eq_add.mp he]
  abel

theorem pair_back_turn (m : ℕ) (hx : x ∈ L) :
    (pair m x)ᴴ * up m L = (source m L x)ᴴ - polar m x := by
  simpa only [conjTranspose_mul,conjTranspose_sub,conjTranspose_conjTranspose,polar_adj] using
    congrArg Matrix.conjTranspose (pair_turn m hx)

end Magnet

end Exciton
