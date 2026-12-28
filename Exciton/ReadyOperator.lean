module

public import Exciton.NumberPieces

/-! Local raising and lowering probabilities with the worst case assigned to excited states. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β : ℝ}
variable {π : Z → T} {G : Links T ι} {g : Net Z R} {a : T} {i j : ι}
    {α : R → ι} {r : R} {θ : R → ℝ} {S : Mat (Finset Z)} {W : Mat (Fock Z)}

namespace Layout
variable (D : Layout T Z U)
variable {c : T}
variable {s : Finset T}
variable {M N : Mat (Fock Z)} {H H' : Mat D.Config}
variable {δ ϕ : ι → ℝ}
open Defect
variable {m k : ℕ} {ν η : ℝ}
variable {w x : ℝ} {V : ι → Mat (Fock Z)}
variable {K : ℕ}
variable {L p n : ℕ} {y : ℝ}

open Thermal
variable {u v τ : ℝ}
variable {C : ℝ}

def movable (m k : ℕ) (a : T) := ∑ i ∈ D.ready m k a, D.unit a i i
def movableSum (m k : ℕ) := ∑ a, D.movable m k a

omit [Fintype T] [DecidableEq T] in
theorem down_room (hK : Fintype.card (D.piece a).X ≤ K) (m : ℕ) :
    D.sizeAt a false - ((D.piece a).leftᶜ.card:ℝ) • (1:Mat (Fock Z)) ≤
      (K:ℝ) • (D.movable (m+1) m a + (1-D.P a)) := by
  have he := smul_le_smul_of_nonneg_left (D.base a).well.cut.le
    (Nat.cast_nonneg (α:=ℝ) (D.piece a).leftᶜ.card)
  refine (sub_le_sub_left he _).trans ?_
  rw [D.number_pieces,add_sub_right_comm,smul_add]
  refine add_le_add ?_ (D.high_bounds hK).2
  rw [← D.unit_proj,Finset.smul_sum,← sum_sub_distrib,movable,ready,sum_filter,Finset.smul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sub_smul]
  obtain ⟨hl,hr⟩ := mem_Icc.mp i.property
  have ht := (card_le_univ (D.piece a).left).trans hK
  split
  · exact smul_le_smul_of_nonneg_right ((sub_le_self _ (Nat.cast_nonneg _)).trans
      (Nat.cast_le.mpr (hr.trans ht))) (D.unit_cut _ _).ge
  next hn =>
    have hz : i.val = (D.piece a).leftᶜ.card := by
      by_contra hh
      exact hn ⟨⟨i.val - 1,mem_Icc.mpr (by omega)⟩,by dsimp; omega⟩
    rw [hz,sub_self,zero_smul,smul_zero]

omit [Fintype T] [DecidableEq T] in
theorem up_room (hK : Fintype.card (D.piece a).X ≤ K) (m : ℕ) :
    ((D.piece a).left.card:ℝ) • (1:Mat (Fock Z)) - D.sizeAt a false ≤
      (K:ℝ) • (D.movable m (m+1) a + (1-D.P a)) := by
  have ht := (card_le_univ (D.piece a).left).trans hK
  have hv (y : ℝ) : y • (1:Mat (Fock Z)) = y • D.P a + y • (1-D.P a) := by
    rw [← smul_add,add_sub_cancel]
  rw [D.number_pieces,hv,add_sub_add_comm,smul_add]
  refine add_le_add ?_ ((sub_le_self _ (D.high_bounds hK).1).trans
    (smul_le_smul_of_nonneg_right (Nat.cast_le.mpr ht) (D.base a).well.cut.flip.ge))
  rw [← D.unit_proj,Finset.smul_sum,← sum_sub_distrib,movable,ready,sum_filter,Finset.smul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sub_smul]
  obtain ⟨hl,hr⟩ := mem_Icc.mp i.property
  split
  · exact smul_le_smul_of_nonneg_right ((sub_le_self _ (Nat.cast_nonneg _)).trans
      (Nat.cast_le.mpr ht)) (D.unit_cut _ _).ge
  next hn =>
    have hz : i.val = (D.piece a).left.card := by
      by_contra hh
      exact hn ⟨⟨i.val + 1,mem_Icc.mpr (by omega)⟩,by dsimp; omega⟩
    rw [hz,sub_self,zero_smul,smul_zero]

end Layout

end Embed

end Exciton
