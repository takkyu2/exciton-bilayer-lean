module

public import Exciton.TensorFloor
public import Exciton.LayerMass

/-! A permutation of sites has a unitary lift on every fixed-number space, with all fermion signs. -/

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

open Virtual
variable {σ₁ : Equiv.Perm X} {σ₂ : Equiv.Perm E}

structure Realizes (σ : Equiv.Perm X) (W : Mat (Fixed X m)) : Prop where
  unit : Wᴴ * W = 1
  reads : ∀ x y, Through W (O m (σ x) (σ y)) (O m x y)

theorem symmetry_sector (σ : Equiv.Perm X) (m : ℕ) :
    ∃ W : Mat (Fixed X m), Realizes σ W := by
  have hc : Orbital.Canonical (fun x => bit (σ x)) := by
    refine ⟨fun _ _ => bit_adj ..,?_⟩
    intro x y p q
    simp only [bit_anti,σ.injective.eq_iff]
  obtain ⟨V,hu,_,he⟩ := hc.unitary rfl
  have ht (x y) : Through V (singleHop (σ x) (σ y)) (singleHop x y) :=
    Through.mul (he x true) (he y false)
  have hk : Through V (Magnet.mass X) (Magnet.mass X) := by
    have hh := Through.sum univ (fun x _ => ht x x)
    rw [Equiv.sum_comp σ (fun x => singleHop x x)] at hh
    exact hh
  have hd : ∀ i j, V i j ≠ 0 → j.card = m → i.card = m := by
    intro i j hn hj
    rw [Through,mass_diag] at hk
    have hh := congrArg (fun R => R i j) hk
    simp only [diagonal_mul,mul_diagonal] at hh
    rw [mul_comm (V i j)] at hh
    exact (show i.card = j.card by exact_mod_cast (mul_right_cancel₀ hn hh)).trans hj
  let W := V.submatrix (fun i : Fixed X m => i.val) (fun j : Fixed X m => j.val)
  have hw : V * dock (X:=X) m = dock (X:=X) m * W := dock_into V _ _ hd
  refine ⟨W,?_,?_⟩
  · calc
      _ = (dock (X:=X) m * W)ᴴ * (dock (X:=X) m * W) := by
        rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Wᴴ,dock_unit,Matrix.mul_one]
      _ = 1 := by
        rw [← hw,conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (dock (X:=X) m)ᴴ,
          hu,Matrix.mul_one,dock_unit]
  intro x y
  have hh : dock (X:=X) m * (O m (σ x) (σ y) * W) = dock (X:=X) m * (W * O m x y) := by
    rw [← Matrix.mul_assoc,← dock_number,Matrix.mul_assoc,← hw,← Matrix.mul_assoc,ht,
      Matrix.mul_assoc,dock_number,← Matrix.mul_assoc,hw,Matrix.mul_assoc]
  have hh' := congrArg (fun R : Matrix (Finset X) (Fixed X m) ℂ => (dock (X:=X) m)ᴴ * R) hh
  simp only [← Matrix.mul_assoc,dock_unit,Matrix.one_mul] at hh'
  exact hh'

end Magnet

end Exciton
