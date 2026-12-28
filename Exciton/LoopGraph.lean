module

public import Exciton.SewnWard

/-! Time is periodic in the trace. The closing edge is retained in the exploration. -/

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

variable {ℰ 𝒜 𝒟 : Finset (Fin n × T)} {o : Fin n × T} {j k : Fin n} {a : T}
open Classical

def depth (j : Fin n) := min j.val (n-1-j.val)

def loop (G : Links T ι) (p q : Fin n × T) : Prop :=
  (p.1 = q.1 ∧ ∃ i, p.2 ∈ G.ends i ∧ q.2 ∈ G.ends i) ∨
  (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val ∨
    depth p.1 = 0 ∧ depth q.1 = 0))

omit [DecidableEq ι] [Fintype ι] [Fintype T] in
theorem loop_symm (G : Links T ι) : Std.Symm (loop G (n:=n)) where
  symm := by
    rintro p q (⟨h,i,ha,hb⟩|⟨h,k⟩)
    · exact .inl ⟨h.symm,i,hb,ha⟩
    exact .inr ⟨h.symm,by tauto⟩

def border (n : ℕ) := univ.filter fun k : Fin n => depth k = 0

theorem border_card (n : ℕ) : (border n).card ≤ 2 := by
  let v (i : Fin n) := decide (i.val = 0)
  have hi : Set.InjOn v (border n) := by
    intro a ha b hb he
    have h₁ := (mem_filter.mp ha).2
    have h₂ := (mem_filter.mp hb).2
    simp [v] at he
    unfold depth at *
    omega
  rw [← card_image_of_injOn hi]
  exact (card_le_univ _).trans (by simp)

omit [DecidableEq ι] in
theorem loop_degree (hd : G.Degree d) (p : Fin n × T) :
    Degree (root p) (loop G) univ (span (d+1)) := by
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

  let S := (sides j ∪ border n).image (fun k => (k,a))
  have ht : (univ.filter (loop G (j,a))) ⊆ (H.image (Prod.mk j) ∪ S) := by
    rintro ⟨k,b⟩ h
    rcases (mem_filter.mp h).2 with ⟨he,i,ha,hb⟩|⟨he,hs⟩
    · exact mem_union_left _ (mem_image.mpr ⟨b,mem_biUnion.mpr
        ⟨i,G.in_star.mpr ha,hb⟩,Prod.ext he rfl⟩)
    apply mem_union_right _
    refine mem_image.mpr ⟨k,?_,Prod.ext rfl he⟩
    simp only [mem_union,sides,border,mem_filter,mem_univ,true_and]
    rcases hs with h'|h'|h'
    · exact .inl (.inl h')
    · exact .inl (.inr h')
    exact .inr h'.2
  refine (card_le_card ht).trans ((card_union_le ..).trans ?_)
  have hu := (card_union_le (sides j) (border n)).trans
    (Nat.add_le_add (sides_card _) (border_card _))
  exact (Nat.add_le_add (card_image_le.trans hc) (card_image_le.trans hu)).trans
    (by unfold span; omega)


end Cascade

end Exciton
