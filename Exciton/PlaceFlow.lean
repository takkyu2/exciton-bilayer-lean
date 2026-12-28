module

public import Exciton.JoinedNet

/-! Translate hopping, adjoint hopping and the uniform repulsion under the CAR equivalence. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y E R : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype E] [Fintype R] {g : Net X E} {f : Net Y R}
    {m n : ℕ} {U : ℝ} {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}

variable {M : Major X Y}

theorem Reorder.motion (h : Reorder M) (G : Net (X ⊕ Y) E) (A : E → ℝ) :
    Through (twoLayer M) (motionOn G A) (Virtual.motion G A) :=
  Through.sum univ (fun i _ => (h.contact (G.dst i) (G.src i)).smul _)

theorem Reorder.adj {A : Mat (Both X Y)} {B : Mat (Fock (X ⊕ Y))} (h : Reorder M)
    (he : Through (twoLayer M) A B) : Through (twoLayer M) Aᴴ Bᴴ := by
  have ht := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul,conjTranspose_mul] at ht
  have hs := congrArg (fun R => twoLayer M * R * twoLayer M) ht
  rw [← Matrix.mul_assoc,h.both,Matrix.one_mul,Matrix.mul_assoc (twoLayer M) (Bᴴ * _),
    Matrix.mul_assoc Bᴴ,h.double,Matrix.mul_one] at hs
  exact hs

theorem Reorder.interaction (h : Reorder M) (i : X ⊕ Y) :
    Through (twoLayer M) (repulsion (allProbes X Y i)) (repulsion (singleHop i i)) := by
  rw [← fields_number,repulsion,repulsion]
  exact ((h.contact i i).real _).sub (channel_push (h.hop i i) (h.hop i i))

def placed (G : Net (X ⊕ Y) E) (U : ℝ) (A : E → ℝ) :=
  U • (∑ i, repulsion (allProbes X Y i)) - (motionOn G A + (motionOn G A)ᴴ)

theorem Reorder.placed_flow (h : Reorder M) {G : Net (X ⊕ Y) E} (hg : Proper G)
    (U : ℝ) (A : E → ℝ) :
    Through (twoLayer M) (placed G U A) (centeredFlow G U A) := by
  rw [placed,centeredFlow_eq hg]
  exact ((Through.sum univ fun i _ => h.interaction i).real U).sub
    ((h.motion G A).add (h.adj (h.motion G A)))

theorem one_sym (g : Net X E) : oneWay g + (oneWay g)ᴴ = linksOf g := by
  simp only [oneWay,linksOf,conjTranspose_sum,conjTranspose_smul,star_trivial,
    singleHop_adj,smul_add,sum_add_distrib]

theorem total_sym (g : Net X E) (f : Net Y R) :
    liftField (totalOne g f) + (liftField (totalOne g f))ᴴ =
      liftField (linksOf g ⊗ₖ (1:Mat (Finset Y))) + liftField ((1:Mat (Finset X)) ⊗ₖ linksOf f) := by
  rw [lift_adj,← lift_add,← lift_add,← one_sym,← one_sym,totalOne]
  simp only [conjTranspose_add,conjTranspose_kronecker,conjTranspose_one,add_kronecker,kronecker_add]
  congr 1
  abel


end Virtual

end Exciton
