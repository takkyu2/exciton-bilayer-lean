module

public import Exciton.ChargeFamily
public import Exciton.Summability

/-! An arbitrary partition of one cell, repeated on a rectangular torus. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Tile

open Torus Magnet Cold Embed
open scoped ComplexOrder ComplexConjugate
variable {ι T : Type} [DecidableEq ι] [Fintype ι] [DecidableEq T] [Fintype T]
    {P N : ι → ℕ} [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
    {U h t : ℝ} {m n r k l p : ℕ} (D : Layout T (Point P) U)

variable (N : ι → ℕ) [∀ i, NeZero (N i)]

def copies : Tiles D.piece (Prod.fst : T × Point N → T) ≃ Box P N :=
  (Equiv.ofBijective (fun z => ((D.piece z.1.1).p z.2,z.1.2)) (by
    constructor
    · rintro ⟨⟨a,s⟩,x⟩ ⟨⟨b,t⟩,y⟩ he
      obtain ⟨hp,hq⟩ := Prod.mk.inj he
      have hab : a = b := (D.label_p a x).symm.trans ((congrArg D.label hp).trans (D.label_p b y))
      subst b
      have hxy : x = y := (D.piece a).injective hp
      change s = t at hq
      subst t y
      rfl
    · rintro ⟨x,s⟩
      obtain ⟨⟨a,z⟩,rfl⟩ := D.bijective.2 x
      exact ⟨⟨(a,s),z⟩,rfl⟩)).trans (coordinates P N).symm

def stack : Layout (T × Point N) (Box P N) U :=
  repeatAt D.piece Prod.fst (copies D N)

omit [DecidableEq T] [Fintype T] in
theorem address (a : T) (s : Point N) (x : (D.piece a).X) :
    within P N (copies D N ⟨(a,s),x⟩) = (D.piece a).p x ∧
    cell P N (copies D N ⟨(a,s),x⟩) = s := by
  have he : coordinates P N (copies D N ⟨(a,s),x⟩) = ((D.piece a).p x,s) :=
    (coordinates P N).apply_symm_apply _
  exact Prod.mk.inj he

omit [DecidableEq T] [Fintype T] in
theorem label (x : Box P N) :
    (stack D N).label x = (D.label (within P N x),cell P N x) := by
  obtain ⟨⟨⟨a,s⟩,u⟩,rfl⟩ := (copies D N).surjective x
  rw [(address D N a s u).1,(address D N a s u).2,D.label_p]
  exact (stack D N).label_p (a,s) u

omit [DecidableEq T] in
theorem first : (stack D N).first = Fintype.card (Point N) * D.first := by
  rw [Layout.first,Fintype.sum_prod_type, Layout.first, Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  change ∑ _ : Point N, (D.piece a).leftᶜ.card = _
  simp

omit [DecidableEq T] in
theorem last : (stack D N).last = Fintype.card (Point N) * D.last := by
  rw [Layout.last,Fintype.sum_prod_type, Layout.last, Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  change ∑ _ : Point N, (D.piece a).left.card = _
  simp

theorem size : Fintype.card (Box P N) = Fintype.card (Point N) * Fintype.card (Point P) := by
  rw [card_box,card_point,card_point,mul_comm]

omit [DecidableEq T] in
theorem complement : D.first + D.last = Fintype.card (Point P) := by
  rw [← Fintype.card_congr (Equiv.ofBijective D.atSite D.bijective)]
  change D.first + D.last = Fintype.card (Σ a, (D.piece a).X)
  rw [Fintype.card_sigma,Layout.first,Layout.last,← sum_add_distrib]
  exact sum_congr rfl fun i _ => card_compl_add_card _


end Tile

end Exciton
