module

public import Exciton.Explore

/-! Combinatorics of a family of cells. Strong bonds are internal to cells. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Weak
open Expansion NormedSpace

open Classical
variable {X E Y : Type} {g : Net X E} {a : X → Y} {Δ : ℕ}
    {Ω S : Finset E} {x y : X} {i j : E}

def touches (g : Net X E) (a : X → Y) (v : Y) (i : E) :=
  a (g.src i) = v ∨ a (g.dst i) = v

def joins (g : Net X E) (a : X → Y) (i j : E) :=
  ∃ v, touches g a v i ∧ touches g a v j

theorem joins_symm (g : Net X E) (a : X → Y) : Std.Symm (joins g a) :=
  ⟨fun _ _ ⟨v,h,k⟩ => ⟨v,k,h⟩⟩

def Incidence (g : Net X E) (a : X → Y) (Ω : Finset E) (Δ : ℕ) :=
  ∀ v, (Ω.filter (touches g a v)).card ≤ Δ

theorem joins_card [DecidableEq E] (hi : Incidence g a Ω Δ) (i : E) :
    (Ω.filter (joins g a i)).card ≤ 2 * Δ := by
  have h : Ω.filter (joins g a i) ⊆ Ω.filter (touches g a (a (g.src i))) ∪
      Ω.filter (touches g a (a (g.dst i))) := by
    intro j hj
    obtain ⟨hj,v,hv,k⟩ := mem_filter.mp hj
    rcases hv with rfl | rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨hj,k⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hj,k⟩)
  rw [two_mul]
  exact (card_le_card h).trans ((card_union_le ..).trans (Nat.add_le_add (hi _) (hi _)))

theorem touches_degree [DecidableEq E] (hi : Incidence g a Ω Δ) (v : Y) :
    Degree (touches g a v) (joins g a) Ω (2 * Δ) :=
  degree_of_local ((hi v).trans (by omega)) (fun i _ => joins_card hi i)

theorem root_degree [DecidableEq E] (hi : Incidence g a Ω Δ) (i : E) :
    Degree (root i) (joins g a) Ω (2 * Δ) := by
  apply degree_of_local _ (fun j _ => joins_card hi j)
  have h : Ω.filter (root i) ⊆ Ω.filter (touches g a (a (g.src i))) := by
    intro j hj
    obtain ⟨hj,h⟩ := mem_filter.mp hj
    change i = j at h
    subst j
    exact mem_filter.mpr ⟨hj,Or.inl rfl⟩
  exact (card_le_card h).trans ((hi _).trans (by omega))

theorem missing_level {n : ℕ} (h : S.card < n) (f : E → ℕ) :
    ∃ k < n, ∀ j ∈ S, f j ≠ k := by
  by_contra! h'
  have ha : range n ⊆ S.image f := fun k hk => mem_image.mpr (h' k (mem_range.mp hk))
  have hb := (card_le_card ha).trans card_image_le
  rw [card_range] at hb
  omega

def Lipschitz (g : Net X E) (a : X → Y) (d : Y → ℕ) (Ω : Finset E) :=
  ∀ j ∈ Ω, d (a (g.dst j)) ≤ d (a (g.src j)) + 1 ∧ d (a (g.src j)) ≤ d (a (g.dst j)) + 1

theorem separate {d : Y → ℕ} (hS : S ⊆ Ω) (hd : Lipschitz g a d Ω) (hx : d (a x) = 0)
    (hs : (reach (touches g a (a x)) (joins g a) S).card < d (a y)) :
    ∃ u : Y → ℝ, u (a x) = 1 ∧ u (a y) = 0 ∧ ∀ j ∈ S, u (a (g.dst j)) = u (a (g.src j)) := by
  let R := reach (touches g a (a x)) (joins g a) S
  obtain ⟨k,hk,hm⟩ := missing_level hs (fun j => min (d (a (g.src j))) (d (a (g.dst j))))
  let P (v : Y) := v = a x ∨ ∃ i ∈ R, touches g a v i
  let u (v : Y) : ℝ := if P v ∧ d v ≤ k then 1 else 0
  have hx' : P (a x) := Or.inl rfl
  refine ⟨u,ite_eq_left ⟨hx',by omega⟩,ite_eq_right (fun h => hk.not_ge h.2),?_⟩
  intro j hj
  have hp {v} (h : touches g a v j) : P v ↔ j ∈ R := by
    constructor
    · rintro (rfl|⟨i,hi,hv⟩)
      · exact reach_closed _ hj (Or.inl h)
      exact edge_mem hi hj ⟨v,hv,h⟩
    exact fun hh => Or.inr ⟨j,hh,h⟩
  unfold u
  simp only [hp (v := a (g.dst j)) (Or.inr rfl),hp (v := a (g.src j)) (Or.inl rfl)]
  by_cases h : j ∈ R
  · have ha := hd j (hS hj)
    have hb := hm j h
    have h' : d (a (g.dst j)) ≤ k ↔ d (a (g.src j)) ≤ k := by omega
    simp only [h']
  simp [h]

end Weak
end Exciton
