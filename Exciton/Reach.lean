module

public import Exciton.Mixed

/-! Reachable edge sets for a rooted expansion. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Expansion
open Classical

variable {E : Type} {b d : E → Prop} {r : E → E → Prop} {I S T : Finset E} {e i : E}

def near (b : E → Prop) (r : E → E → Prop) (I : Finset E) (e : E) :=
  b e ∨ ∃ j ∈ I, r j e

theorem near_mono (h : I ⊆ T) (he : near b r I e) : near b r T e := by
  rcases he with h₁ | ⟨j,hj,h₂⟩
  · exact Or.inl h₁
  exact Or.inr ⟨j,h hj,h₂⟩

def ClosedAt (b : E → Prop) (r : E → E → Prop) (S T : Finset E) :=
  ∀ e ∈ S, near b r T e → e ∈ T

/-- The smallest set closed under exploration of active edges in S. -/
def reach (b : E → Prop) (r : E → E → Prop) (S : Finset E) :=
  S.filter fun e => ∀ T, ClosedAt b r S T → e ∈ T

theorem reach_sub : reach b r S ⊆ S := filter_subset _ _

theorem reach_min (h : ClosedAt b r S T) : reach b r S ⊆ T :=
  fun _ he => (mem_filter.mp he).2 T h

theorem reach_closed : ClosedAt b r S (reach b r S) :=
  fun _ he hn => mem_filter.mpr ⟨he,fun _ h => h _ he (near_mono (reach_min h) hn)⟩

theorem reach_mono (h : I ⊆ S) : reach b r I ⊆ reach b r S :=
  reach_min fun _ he => reach_closed _ (h he)

@[simp] theorem reach_empty : reach b r ∅ = ∅ := by simp [reach]

theorem reach_grow [DecidableEq E] (hi : reach b r I = I) (hn : near b r I e) :
    reach b r (insert e I) = insert e I := by
  apply Subset.antisymm reach_sub
  have h : I ⊆ reach b r (insert e I) := by
    simpa only [hi] using reach_mono (b := b) (r := r) (subset_insert e I)
  exact insert_subset (reach_closed _ (mem_insert_self ..) (near_mono h hn)) h

theorem reach_stop [DecidableEq E] (h : ∀ e ∈ T, ¬ near b r I e) :
    reach b r (I ∪ T) ⊆ I := by
  apply reach_min
  intro e he hn
  exact (mem_union.mp he).resolve_right fun ht => h e ht hn

def root (i e : E) := i = e

theorem root_mem (hi : i ∈ S) (r : E → E → Prop) : i ∈ reach (root i) r S :=
  reach_closed _ hi (Or.inl rfl)

theorem edge_mem (hi : i ∈ reach b r S) (he : e ∈ S) (hr : r i e) : e ∈ reach b r S :=
  reach_closed _ he (Or.inr ⟨i,hi,hr⟩)

theorem reach_root_sub (hi : i ∈ reach b r S) : reach (root i) r S ⊆ reach b r S := by
  apply reach_min
  rintro e he (h|h)
  · exact (show i = e from h) ▸ hi
  exact reach_closed e he (Or.inr h)

theorem reach_root_eq (hr : Std.Symm r) (hi : i ∈ S) (he : e ∈ reach (root i) r S) :
    reach (root e) r S = reach (root i) r S := by
  apply Subset.antisymm (reach_root_sub he)
  apply reach_root_sub
  by_contra hn
  let D := S \ reach (root e) r S
  have hD : ClosedAt (root i) r S D := by
    rintro j hj (h|⟨k,hk,h⟩)
    · change i = j at h
      subst j
      exact mem_sdiff.mpr ⟨hi,hn⟩
    · exact mem_sdiff.mpr ⟨hj,fun hm => (mem_sdiff.mp hk).2
        (edge_mem hm (mem_sdiff.mp hk).1 (hr.symm _ _ h))⟩
  exact (mem_sdiff.mp (reach_min hD he)).2 (root_mem (reach_sub he) r)

def cut (b : E → Prop) (r : E → E → Prop) (n : ℕ) (c : Finset E → ℂ) (S : Finset E) :=
  if n ≤ (reach b r S).card then c S else 0

/-- A uniform bound on the number of edges that may be examined from a given set. -/
def Degree (b : E → Prop) (r : E → E → Prop) (Ω : Finset E) (C : ℕ) :=
  ∀ I ⊆ Ω, (Ω.filter (near b r I)).card ≤ C * (I.card + 1)

theorem degree_of_local [DecidableEq E] {Ω : Finset E} {C : ℕ}
    (hb : (Ω.filter b).card ≤ C) (hr : ∀ i ∈ Ω, (Ω.filter (r i)).card ≤ C) :
    Degree b r Ω C := by
  intro I hI
  have h : Ω.filter (near b r I) ⊆ Ω.filter b ∪ I.biUnion (fun i => Ω.filter (r i)) := by
    intro j hj
    obtain ⟨hj,ha|⟨i,hi,ha⟩⟩ := mem_filter.mp hj
    · exact mem_union_left _ (mem_filter.mpr ⟨hj,ha⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hj,ha⟩⟩)
  calc
    _ ≤ _ := card_le_card h
    _ ≤ _ := card_union_le ..
    _ ≤ C + ∑ _i ∈ I, C := Nat.add_le_add hb
      (card_biUnion_le.trans (sum_le_sum fun i hi => hr i (hI hi)))
    _ = _ := by simp; ring

end Expansion
end Exciton
