module

public import Exciton.MirrorSector

/-! Bipartite particle-hole symmetry on both strings preserves the original repulsive interaction. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Mirror
open Magnet
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {g : Net X E}
    {m n : ℕ} {x y : X} {L : Finset X}

variable (h : m+n = Fintype.card X)

theorem kinetic_turn (hp : Proper g) (hs : Alternating g L) (A : E → ℝ) :
    (invert h L).change (kinetic g m A) = kinetic g n (-A) := by
  have h₁ (e : E) : (invert h L).change (O m (g.dst e) (g.src e)) =
      O n (g.src e) (g.dst e) := by
    rw [hopping h L (hp e),hs e,neg_mul,paint_sq,neg_neg,one_smul]
  have h₂ (e : E) : (invert h L).change (O m (g.src e) (g.dst e)) =
      O n (g.dst e) (g.src e) := by
    rw [hopping h L (hp e).symm,hs e,mul_neg,paint_sq,neg_neg,one_smul]
  simp only [kinetic,walk,conjTranspose_sum,conjTranspose_smul,Complex.star_def,weight_conj,
    Pi.neg_apply,neg_neg,O_adj,map_add,map_sum,map_smul,h₁,h₂]
  rw [add_comm]

theorem repulsion (L : Finset X) :
    (invert h L).duplicate.change
      ((m:ℂ) • (1 : Mat (Sector X m)) - ∑ x : X, O m x x ⊗ₖ O m x x) =
      (n:ℂ) • (1 : Mat (Sector X n)) - ∑ x : X, O n x x ⊗ₖ O n x x := by
  have hl (A B C : Mat (Fixed X n)) : (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
    ext i j
    exact sub_mul _ _ _
  simp only [map_sub,map_smul,map_one,map_sum,Signs.kron,number,hl,kron_sub_right,
    sum_sub_distrib,← kron_sum_left,← kron_sum_right,number_sum,smul_kronecker,
    kronecker_smul,one_kronecker_one]
  rw [sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ,← h,Nat.cast_add,add_smul]
  abel

theorem hamiltonian (hp : Proper g) (hs : Alternating g L) (U : ℝ) (A B : E → ℝ) :
    (invert h L).duplicate.change (H g m U A B) = H g n U (-A) (-B) := by
  rw [H_pair hp,H_pair hp,map_add,Signs.real_smul,repulsion,map_sub,map_neg,
    Signs.kron,Signs.kron,map_one,kinetic_turn h hp hs,kinetic_turn h hp hs]

theorem thermal (hp : Proper g) (hs : Alternating g L) (U β : ℝ) (A B : E → ℝ) :
    (invert h L).duplicate.change (heat g m U β A B) = heat g n U β (-A) (-B) := by
  rw [heat,heat,Signs.exponential,Signs.real_smul,hamiltonian h hp hs]

end Mirror

end Exciton
