module

public import Exciton.VortAmount

/-! Cut a sparse integer current across two empty distance levels. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


variable {M : Type} [AddCommGroup M] {f g : Point N → M}
    {a : ι} {c : ZMod (N i)} {q : Faces N} {u : Lines N}


omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem empty_pair (ho : o ∈ X) :
    ∃ k < X.card, ∀ x ∈ X, distance o x ≤ 2*k ∨ 2*k+2 < distance o x := by
  let f (x : Point N) := (distance o x - 1)/2
  have hn : ¬ range X.card ⊆ (X.erase o).image f := by
    intro h
    have ht := (card_le_card h).trans card_image_le
    rw [card_range] at ht
    exact (card_lt_card (erase_ssubset ho)).not_ge ht
  obtain ⟨k,hk,he⟩ := not_subset.mp hn
  refine ⟨k,mem_range.mp hk,fun x hx => ?_⟩
  by_contra! hh
  have hxo : x ≠ o := fun e => by subst x; simp at hh
  exact he (mem_image.mpr ⟨x,mem_erase.mpr ⟨hxo,hx⟩,by unfold f; omega⟩)

theorem cleave (ho : o ∈ X) (hd : ¬ X ⊆ ball o (2*X.card)) :
    ∃ Y Z, Y ⊂ X ∧ Z ⊂ X ∧ Y ∪ Z = X ∧ apart Y Z 2 := by
  obtain ⟨k,hk,h⟩ := empty_pair ho
  let Y := X.filter (fun x => distance o x ≤ 2*k)
  let Z := X.filter (fun x => ¬distance o x ≤ 2*k)
  refine ⟨Y,Z,⟨filter_subset ..,fun he => hd fun x hx =>
    mem_ball.mpr ((mem_filter.mp (he hx)).2.trans (by omega))⟩,
    ⟨filter_subset ..,fun he => (mem_filter.mp (he ho)).2 (by simp)⟩,
    filter_union_filter_not_eq ..,?_⟩
  intro x hx y hy
  obtain ⟨_,ha⟩ := mem_filter.mp hx
  obtain ⟨hy,hb⟩ := mem_filter.mp hy
  have := (h y hy).resolve_left hb
  have := tri o x y
  omega

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem split_sites (hs : onSites q (Y ∪ Z)) (hd : Disjoint Y Z) :
    ∃ p v : Faces N, q = p+v ∧ onSites p Y ∧ onSites v Z := by
  let t (X : Finset (Point N)) (x : Point N) := if x ∈ X then q x else 0
  refine ⟨t Y,t Z,?_,fun x hx => by simp [t,hx],fun x hx => by simp [t,hx]⟩
  funext x
  by_cases hy : x ∈ Y
  · have hz : x ∉ Z := fun h => disjoint_left.mp hd hy h
    simp [t,hy,hz]
  by_cases hz : x ∈ Z
  · simp [t,hy,hz]
  simp [t,hy,hz,hs x (by simp [hy,hz])]

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem curl_add (u v : Lines N) : curl (u+v) = curl u + curl v := by
  funext x i j
  simp only [curl,Pi.add_apply]
  abel

end Exciton.Boreas.Vortex
