module

public import Exciton.ProjectionStep

/-! Single-species particle-number embeddings, creation matrices and parity phases. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y E R : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype E] [Fintype R] {g : Net X E} {f : Net Y R}
    {m n : ℕ} {U : ℝ} {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}

def dock (m : ℕ) : Matrix (Finset X) (Fixed X m) ℂ :=
  Matrix.of fun i j => if i = j.val then 1 else 0

def dockPair (m n : ℕ) : Matrix (Finset X × Finset Y) (Duo X Y m n) ℂ :=
  dock m ⊗ₖ dock n

theorem dock_unit (m : ℕ) : (dock (X:=X) m)ᴴ * dock (X:=X) m = 1 := by
  ext i j
  simp [dock,Matrix.mul_apply,Matrix.one_apply,Subtype.val_inj,eq_comm]

theorem dock_zero (m : ℕ) : (dock (X:=X) (m+1))ᴴ * dock (X:=X) m = 0 := by
  ext i j
  have he : i.val ≠ j.val := by intro h; have := congrArg Finset.card h; rw [i.property,j.property] at this; omega
  simp [dock,Matrix.mul_apply,he.symm]

theorem dock_into (A : Mat (Finset X)) (m n : ℕ)
    (h : ∀ i j : Finset X, A i j ≠ 0 → j.card = n → i.card = m) :
    A * dock n = dock m * A.submatrix (fun i : Fixed X m => i.val) (fun j : Fixed X n => j.val) := by
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [dock,of_apply,submatrix_apply,mul_ite,ite_mul,
    mul_one,one_mul,mul_zero,zero_mul,sum_ite_eq',mem_univ,ite_true]
  by_cases hi : i.card = m
  · let a : Fixed X m := ⟨i,hi⟩
    have he : ∀ b : Fixed X m, i = b.val ↔ a = b := by
      intro b; change a.val = b.val ↔ a = b; exact Subtype.val_inj
    simp [he,a]
  have he : ∀ b : Fixed X m, i ≠ b.val := fun b e => hi (e.symm ▸ b.property)
  have hz : A i j.val = 0 := by by_contra hn; exact hi (h _ _ hn j.property)
  simp [he,hz]

theorem dock_up (x : X) (m : ℕ) : bit x true * dock m = dock (m+1) * inc m x := by
  apply dock_into
  intro i j hn hj; rw [(inc_support hn).2.2,hj]

theorem dock_down (x : X) (m : ℕ) :
    bit x false * dock (m+1) = dock m * (inc m x)ᴴ := by
  rw [inc,conjTranspose_submatrix,bit_adj,Bool.not_true]
  apply dock_into
  intro i j hn hj
  have he : bit x true j i ≠ 0 := by
    rw [show bit x true = (bit x false)ᴴ by simp,conjTranspose_apply]
    simpa using hn
  have := (inc_support he).2.2
  omega

theorem dock_number (x y : X) (m : ℕ) : Through (dock m) (singleHop x y) (O m x y) := by
  apply dock_into
  exact fun i j h hj => (singleHop_preserves h).trans hj

theorem dock_sign (m : ℕ) : parity X * dock m = ((-1:ℂ)^m) • dock m := by
  ext i j
  rw [parity,diagonal_mul]
  by_cases h : i = j.val
  · subst i; simp [j.property]
  simp [dock,h]

theorem sign_dock (m : ℕ) : (dock m)ᴴ * parity X = ((-1:ℂ)^m) • (dock m)ᴴ := by
  simpa using congrArg Matrix.conjTranspose (dock_sign (X:=X) m)


end Virtual

end Exciton
