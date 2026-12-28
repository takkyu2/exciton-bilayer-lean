module

public import Exciton.SpeciesLie

/-! Species rotations commute with a spin-independent hop and with the on-site term. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Rotation

open Embed Weak Virtual Magnet Cold Orbital Circuit
open scoped ComplexOrder ComplexConjugate Kronecker MatrixOrder

variable {Z T ι R : Type} [Fintype Z] [DecidableEq Z] [Fintype T] [DecidableEq T]
    [Fintype ι] [DecidableEq ι] [Fintype R] {G : Links T ι} {α : R → ι}
    {g : Net Z R} {x y u v : Z} {i : ι} {a c : T} {U : ℝ}

theorem psi_bond (x y : Z) :
    bondOp x y = psi (x,false) (y,false) + psi (x,true) (y,true) := by
  rw [psi_same,psi_same]
  rfl

theorem spin_bracket (u x y : Z) :
    bracket (upAt u) (bondOp x y) =
      (if u = x then psi (u,false) (y,true) else 0) -
      (if u = y then psi (x,false) (u,true) else 0) := by
  rw [upAt,psi_bond,map_add,psi_lie,psi_lie]
  simp [sub_eq_add_neg,add_comm]

theorem charge_bracket (u x y : Z) (b : Bool) :
    bracket (chargeAt u) (psi (x,b) (y,b)) =
      ((if u = x then (1:ℂ) else 0) - (if u = y then 1 else 0)) •
        ((if b then (-1:ℂ) else 1) • psi (x,b) (y,b)) := by
  rw [chargeAt,Virtual.opposite,map_sub,psi_lie,psi_lie]
  by_cases h : u = x
  · subst x
    by_cases k : u = y
    · subst y; cases b <;> simp
    cases b <;> simp [k,Ne.symm k]
  by_cases k : u = y
  · subst y; cases b <;> simp [h,Ne.symm h]
  cases b <;> simp [h,Ne.symm h,k,Ne.symm k]

theorem pulse_site (x : Z) :
    siteOp x = bondOp x x - (1/2:ℝ) • (bondOp x x * bondOp x x) := by
  have ht : singleHop x x * singleHop x x = singleHop x x := by
    rw [singleHop_diag,diagonal_mul_diagonal]
    congr 1
    ext s
    simp
  simp only [siteOp,repulsion,bondOp,liftField,Matrix.add_mul,Matrix.mul_add,channel_mul,
    Matrix.one_mul,Matrix.mul_one,ht]
  module

theorem spin_site (x y : Z) : Commute (upAt x) (siteOp y) := by
  have h : bracket (upAt x) (bondOp y y) = 0 := by
    rw [spin_bracket]
    by_cases hx : x = y <;> simp [*]
  have he : Commute (upAt x) (bondOp y y) := sub_eq_zero.mp h
  rw [pulse_site]
  exact he.sub_right ((he.mul_right he).smul_right _)

end Rotation

end Exciton
