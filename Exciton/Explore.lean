module

public import Exciton.TreeCost

/-! Resum the unexplored bonds exactly. This avoids any normalization by an extensive reference problem. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Expansion
open Classical

variable {E : Type} [DecidableEq E] {b : E → Prop} {r : E → E → Prop}
    {Ω I T : Finset E} {c : Finset E → ℂ} {N : ℝ} {C D : ℕ}

def Control (c : Finset E → ℂ) (Ω : Finset E) (N : ℝ) (C : ℕ) :=
  ∀ I ⊆ Ω, ∀ T ⊆ Ω, Disjoint I T →
    ‖subtotal c I T‖ ≤ N * miss C ^ (Ω \ (I ∪ T)).card * small C ^ I.card

theorem count_missed (hI : I ⊆ Ω) (hT : T ⊆ Ω) (hIT : Disjoint I T)
    (hD : Ω.card = D + I.card + T.card) : (Ω \ (I ∪ T)).card = D := by
  rw [card_sdiff_of_subset (union_subset hI hT),card_union_of_disjoint hIT]
  omega

theorem explore_aux (hd : Degree b r Ω C) (hc : Control c Ω N C) (hN : 0 ≤ N) (n : ℕ)
    (hI : I ⊆ Ω) (hT : T ⊆ Ω) (hIT : Disjoint I T) (hD : Ω.card = D + I.card + T.card)
    (hR : reach b r I = I) (hA : ∀ j ∈ Ω, j ∉ I → j ∉ T → near b r I j) :
    ‖subtotal (cut b r n c) I T‖ * budget C n D I.card ≤ 9 * N := by
  induction T using Finset.strongInductionOn generalizing D I with
  | _ T ih =>
    by_cases hn : n ≤ I.card
    · have h : subtotal (cut b r n c) I T = subtotal c I T := by
        refine subtotal_congr fun S _ => ite_eq_left (hn.trans ?_)
        have hm : reach b r I ⊆ reach b r (I ∪ S) := reach_mono subset_union_left
        rw [hR] at hm
        exact card_le_card hm
      rw [h]
      have he := count_missed hI hT hIT hD
      have hm : (Ω \ (I ∪ T)) ⊆ Ω.filter (near b r I) := by
        intro j hj
        obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
        exact mem_filter.mpr ⟨hj,hA j hj (fun h => hj' (mem_union_left _ h))
          (fun h => hj' (mem_union_right _ h))⟩
      have hb := (card_le_card hm).trans (hd I hI)
      have h₁ := hc I hI T hT hIT
      rw [he] at hb h₁
      exact spend hN hn hb h₁
    by_cases h : ∃ e ∈ T, near b r I e
    · obtain ⟨e,he,hnr⟩ := h
      have heI : e ∉ I := disjoint_right.mp hIT he
      have hst := erase_ssubset he
      have het : e ∉ T.erase e := notMem_erase _ _
      have htc := card_erase_add_one he
      have hT' := (erase_subset e T).trans hT
      have hd' := hIT.mono_right (erase_subset e T)
      have hA' : ∀ j ∈ Ω, j ∉ I → j ∉ T.erase e → near b r I j := by
        intro j hj hnI hnT
        by_cases hje : j = e
        · rwa [hje]
        exact hA _ hj hnI fun ht => hnT (mem_erase.mpr ⟨hje,ht⟩)
      have h₁ := ih _ hst (D := D+1) hI hT' hd' (by omega) hR hA'
      have hci := card_insert_of_notMem heI
      have h₂ := ih _ hst (D := D) (insert_subset (hT he) hI) hT'
        (disjoint_insert_left.mpr ⟨het,hd'⟩) (by omega) (reach_grow hR hnr)
        (fun j hj hnI hnT => near_mono (subset_insert e I)
          (hA' j hj (fun hij => hnI (mem_insert_of_mem hij)) hnT))
      rw [hci] at h₂
      have hs := subtotal_insert (cut b r n c) (I := I) het
      rw [insert_erase he] at hs
      rw [hs]
      exact (mul_le_mul_of_nonneg_right (norm_add_le _ _) (budget_pos ..).le).trans
        (fork hN h₁ h₂)
    · have h₀ : subtotal (cut b r n c) I T = 0 := by
        apply sum_eq_zero
        intro S hS
        have hh : reach b r (I ∪ S) ⊆ I :=
          reach_stop fun e he he' => h ⟨e,mem_powerset.mp hS he,he'⟩
        exact ite_eq_right fun hg => hn (hg.trans (card_le_card hh))
      rw [h₀,norm_zero,zero_mul]
      positivity

theorem explore (hd : Degree b r Ω C) (hc : Control c Ω N C) (hN : 0 ≤ N) (n : ℕ) :
    ‖subtotal (cut b r n c) ∅ Ω‖ ≤ 9 * N / 2 ^ n := by
  have h := explore_aux hd hc hN n (D := 0) (empty_subset Ω) (Subset.refl Ω)
    (disjoint_empty_left ..) (by simp) reach_empty (fun _ hj _ hn => (hn hj).elim)
  rw [le_div_iff₀ (by positivity)]
  simpa only [budget,card_empty,pow_zero,mul_one] using h

theorem long_only {f : Finset E → ℂ} (hd : Degree b r Ω C)
    (hc : Control (mixed f) Ω N C) (hN : 0 ≤ N) (n : ℕ)
    (hz : ∀ S ⊆ Ω, (reach b r S).card < n → f S = 0) : ‖f Ω‖ ≤ 9 * N / 2 ^ n := by
  have he : subtotal (cut b r n (mixed f)) ∅ Ω = subtotal (mixed f) ∅ Ω := by
    apply subtotal_congr
    intro S hS
    rw [empty_union,cut]
    split
    · rfl
    next h =>
      exact (mixed_vanish _ fun T hT => hz _ (hT.trans hS)
        (lt_of_le_of_lt (card_le_card (reach_mono hT)) (not_le.mp h))).symm
  have h := explore hd hc hN n
  rwa [he,recover] at h

end Expansion
end Exciton
