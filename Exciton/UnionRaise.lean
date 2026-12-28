module

public import Exciton.UnionSplit

/-! Independent pair rotations of the unperturbed union and of its inverse. -/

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

def toneX (L : Finset X) : X ⊕ Y → ℂ := Sum.elim (color L) (fun _ => 0)
def toneY (O' : Finset Y) : X ⊕ Y → ℂ := Sum.elim (fun _ => 0) (color O')

def riseX (L : Finset X) : Mat (Both X Y) := stateSum (fields X Y) (toneX L)
def riseY (O' : Finset Y) : Mat (Both X Y) := stateSum (fields X Y) (toneY O')

theorem commSum {I J : Type} [Fintype I] [Fintype J]
    {A : J → Mat I} {B : Mat I} (h : ∀ j, Commute (A j) B) :
    Commute (∑ j, A j) B := by
  rw [Commute,SemiconjBy,Matrix.sum_mul,Matrix.mul_sum]
  exact sum_congr rfl fun j _ => (h j).eq

theorem commute_union (U : ℝ) (σ : X ⊕ Y → ℂ)
    (hl : ∀ i, σ (.inl (g.dst i)) + σ (.inl (g.src i)) = 0)
    (hr : ∀ i, σ (.inr (f.dst i)) + σ (.inr (f.src i)) = 0) :
    Commute (unionH g f U) (stateSum (fields X Y) σ) := by
  have h := fields_car X Y
  rw [unionH_eq]
  refine Commute.sub_left (Commute.sub_left ((commSum ?_).smul_left _)
    (Commute.add_left ?_ ?_)) (((Commute.one_left _).add_left (Commute.one_left _)).smul_left _)
  · intro i
    rw [← fields_number]
    exact h.onsite i σ
  · rw [linksOf,kron_sum_left,lift_sum]
    apply commSum
    intro i
    rw [smul_kronecker,lift_real,add_kronecker,← first_side,← first_side]
    exact (h.edge σ (hl i)).smul_left _
  rw [linksOf,kron_sum_right,lift_sum]
  apply commSum
  intro i
  rw [kronecker_smul,lift_real,kronecker_add,← last_side,← last_side]
  exact (h.edge σ (hr i)).smul_left _

theorem commAdj {I : Type} [Fintype I] {A B : Mat I} (h : Commute A B) :
    Commute Aᴴ Bᴴ := by
  rw [Commute,SemiconjBy]
  simpa only [conjTranspose_mul] using congrArg Matrix.conjTranspose h.eq.symm

theorem commute_greenX (hs : Alternating g L) (f : Net Y R) (U : ℝ) :
    Commute (green (unionH_hermitian g f U)) (riseX L) := by
  apply diagFun_commutes
  exact commute_union U _ (fun i => eq_neg_iff_add_eq_zero.mp (hs i)) (fun _ => add_zero 0)

theorem commute_greenY (g : Net X E) (ks : Alternating f O') (U : ℝ) :
    Commute (green (unionH_hermitian g f U)) (riseY O') := by
  apply diagFun_commutes
  exact commute_union U _ (fun _ => add_zero 0) (fun i => eq_neg_iff_add_eq_zero.mp (ks i))


end Virtual

end Exciton
