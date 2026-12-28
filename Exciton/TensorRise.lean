module

public import Exciton.TensorLocal

/-! Between adjacent weights the change of transverse order is measured by a mixed tensor. -/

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

theorem site_raise (m : ℕ) (L : Finset X) (x y : X) :
    up m L * (O m x y ⊗ₖ O m x y) =
      pair m x * (source m L y)ᴴ := by
  cases m with
  | zero =>
    have ho : O 0 x y = 0 := by
      ext s t
      have hs : s.val = ∅ := card_eq_zero.mp s.property
      simp [O,hs,singleHop_apply]
    simp [ho,source_empty]
  | succ m =>
    rw [← block_exciton,← pair_product,← Matrix.mul_assoc,raise_pair,Matrix.mul_assoc,
      source_step,conjTranspose_mul,conjTranspose_conjTranspose]

theorem trans_change (m : ℕ) (hx : x ∈ L) (hy : y ∈ L) :
    up m L * transverse m x y - transverse (m+1) x y * up m L = mixed m x y := by
  rw [transverse,transverse,Matrix.mul_add,Matrix.add_mul,site_raise m L,site_raise m L,
    ← block_exciton,← block_exciton,← pair_product,← pair_product,
    Matrix.mul_assoc (pair m x),Matrix.mul_assoc (pair m y),
    pair_back_turn m hx,pair_back_turn m hy,mixed,Matrix.mul_sub,Matrix.mul_sub]
  abel

theorem vert_change (m : ℕ) (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) :
    vertical (m+1) x y * up m L - up m L * vertical m x y = mixed m x y + mixed m x y := by
  rw [vertical,vertical,Matrix.mul_assoc,polar_change _ hy, Matrix.mul_add, Matrix.mul_add,
    ← Matrix.mul_assoc,polar_change _ hx,Matrix.add_mul,Matrix.add_mul,polar_at _ hne,
    Matrix.mul_assoc,mixed]
  abel

def scalarSpin (m : ℕ) (x y : X) :=
  vertical m x y + transverse m x y + transverse m x y

theorem spin_through (m : ℕ) (hx : x ∈ L) (hy : y ∈ L) (hne : x ≠ y) :
    Through (up m L) (scalarSpin (m+1) x y) (scalarSpin m x y) := by
  simp only [scalarSpin,Through,Matrix.add_mul,Matrix.mul_add]
  rw [sub_eq_iff_eq_add.mp (trans_change m hx hy),
    sub_eq_iff_eq_add.mp (vert_change m hx hy hne)]
  abel

end Magnet

end Exciton
