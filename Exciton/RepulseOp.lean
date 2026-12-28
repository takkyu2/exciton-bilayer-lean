module

public import Exciton.Creators

/-! Centering the interaction makes the on-site commutator with the ladder vanish. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A B C R : Mat I} {D : Mat J} {V : Matrix I J ℂ}

variable {X : Type} [DecidableEq X] {c : X → Mat I} {x y z : X}

def repulsion (A : Mat I) := (1/2:ℝ) • liftField A - channel A A

theorem Creators.left (h : Creators c) (x : X) : c x * (c x)ᴴ * c x = c x := by
  have he : c x * c x = 0 := by
    have hh := h.odd x x
    rw [← two_smul ℝ] at hh
    exact (smul_eq_zero.mp hh).resolve_left (by norm_num)
  simpa only [← Matrix.mul_assoc (c x) (c x),he,Matrix.zero_mul,sub_zero,ite_true] using
    h.move x x x

theorem Creators.right (h : Creators c) (x : X) : c x * (c x * (c x)ᴴ) = 0 := by
  have hh := h.move x x x
  rw [h.left,ite_eq_left rfl] at hh
  exact sub_eq_self.mp hh

theorem Creators.at_site (h : Creators c) (x : X) (y : X) :
    Commute (repulsion (c x * (c x)ᴴ)) (channel (c y) (c y)) := by
  by_cases he : x = y
  · subst y
    rw [Commute,SemiconjBy,repulsion,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      liftField,Matrix.add_mul,Matrix.mul_add]
    simp only [channel_mul,one_mul,mul_one,h.left,h.right,channel_zero_l,channel_zero_r,
      add_zero,smul_zero,sub_zero]
    module
  have hc : Commute (c x * (c x)ᴴ) (c y) :=
    sub_eq_zero.mp ((h.move x x y).trans (ite_eq_right he))
  exact ((commute_lift hc).smul_left _).sub_left (by
    rw [Commute,SemiconjBy,channel_mul,channel_mul,hc.eq])

variable [Fintype X]

theorem Creators.onsite (h : Creators c) (x : X) (σ : X → ℂ) :
    Commute (repulsion (c x * (c x)ᴴ)) (stateSum c σ) := by
  rw [Commute,SemiconjBy,stateSum,Matrix.sum_mul,Matrix.mul_sum]
  exact sum_congr rfl fun i _ => ((h.at_site x i).smul_right (σ i)).eq


end Virtual

end Exciton
