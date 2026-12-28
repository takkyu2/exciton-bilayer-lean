module

public import Exciton.RowHeat

/-! Spacetime connected sets on an open stack of layers have bounded exploration degree. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Cascade

open Cold Magnet Virtual Circuit Defect Thermal Embed Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {I T ι : Type} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
    [Fintype ι] [DecidableEq ι] {n d L : ℕ} {G : Links T ι}
    {A B X : Mat I} {M Q : Fin n → Mat I}

open Classical

def step (G : Links T ι) (p q : Fin n × T) : Prop :=
  (p.1 = q.1 ∧ ∃ i, p.2 ∈ G.ends i ∧ q.2 ∈ G.ends i) ∨
  (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))

omit [DecidableEq ι] [Fintype ι] [Fintype T] in
theorem step_symm (G : Links T ι) : Std.Symm (step G (n:=n)) where
  symm := by
    rintro p q (⟨h,i,ha,hb⟩|⟨h,k⟩)
    · exact .inl ⟨h.symm,i,hb,ha⟩
    exact .inr ⟨h.symm,k.symm⟩

def sides (j : Fin n) := univ.filter fun k : Fin n => j.val + 1 = k.val ∨ k.val + 1 = j.val

theorem sides_card (j : Fin n) : (sides j).card ≤ 2 := by
  let v (i : Fin n) := decide (i.val < j.val)
  have hi : Set.InjOn v (sides j) := by
    intro a ha b hb he
    have h₁ := (mem_filter.mp ha).2
    have h₂ := (mem_filter.mp hb).2
    simp [v] at he
    omega
  rw [← card_image_of_injOn hi]
  exact (card_le_univ _).trans (by simp)

def span (d : ℕ) := 2*d+2

omit [DecidableEq ι] in
theorem step_degree (hd : G.Degree d) (p : Fin n × T) :
    Degree (root p) (step G) univ (span d) := by
  apply degree_of_local
  · have he : univ.filter (root p) ⊆ ({p} : Finset (Fin n × T)) := fun x hx =>
      mem_singleton.mpr (Eq.symm ((mem_filter.mp hx).2 : p = x))
    exact (card_le_card he).trans (by rw [card_singleton,span]; omega)
  rintro ⟨j,a⟩ _
  let H := (G.starAt a).biUnion G.ends
  have hc : H.card ≤ 2*d := by
    calc
      _ ≤ ∑ i ∈ G.starAt a, (G.ends i).card := card_biUnion_le
      _ ≤ ∑ _ ∈ G.starAt a, 2 := sum_le_sum fun i _ => by simp [Links.ends,G.proper i]
      _ ≤ 2*d := by simp; have := hd a; omega
  let S := (sides j).image (fun k => (k,a))
  have ht : (univ.filter (step G (j,a))) ⊆ (H.image (Prod.mk j) ∪ S) := by
    rintro ⟨k,b⟩ h
    rcases (mem_filter.mp h).2 with ⟨he,i,ha,hb⟩|⟨he,hs⟩
    · exact mem_union_left _ (mem_image.mpr ⟨b,mem_biUnion.mpr
        ⟨i,G.in_star.mpr ha,hb⟩,Prod.ext he rfl⟩)
    exact mem_union_right _ (mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_univ _,hs⟩,Prod.ext rfl he⟩)
  exact (card_le_card ht).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_image_le.trans hc) (card_image_le.trans (sides_card _))))

end Cascade

end Exciton
