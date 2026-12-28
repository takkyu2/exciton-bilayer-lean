module

public import Exciton.Explore

/-! Cancellation component by component in a sum with one marked edge. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Expansion
open Classical

variable {E : Type} [DecidableEq E] {r : E → E → Prop} {Ω S : Finset E}
    {n : ℕ} {f : E → Finset E → ℂ} {C : ℕ} {N : ℝ}

theorem root_fiber (hr : Std.Symm r) {i : E} (hi : i ∈ S) :
    S.filter (fun j => reach (root j) r S = reach (root i) r S) = reach (root i) r S := by
  ext j
  rw [mem_filter]
  exact ⟨fun ⟨hj,h⟩ => h ▸ root_mem hj r,fun h => ⟨reach_sub h,reach_root_eq hr hi h⟩⟩

theorem mark_cut (hr : Std.Symm r) (hS : S ⊆ Ω)
    (hf : ∀ j ∈ Ω, ∀ T ⊆ Ω, j ∉ T → f j T = 0)
    (hz : ∀ i ∈ S, (reach (root i) r S).card < n → ∀ T ⊆ S,
      ∑ j ∈ reach (root i) r S, f j T = 0) :
    ∑ i ∈ Ω, mixed (f i) S = ∑ i ∈ Ω, cut (root i) r n (mixed (f i)) S := by
  have hm (i : E) (hi : i ∈ Ω) (hn : i ∉ S) : mixed (f i) S = 0 :=
    mixed_vanish _ fun T hT => hf i hi T (hT.trans hS) fun h => hn (hT h)
  rw [← sum_subset hS hm,← sum_subset hS (f := fun i => cut (root i) r n (mixed (f i)) S)
    (fun i hi hn => by simp [cut,hm i hi hn])]
  let p i := reach (root i) r S
  have ha : ∀ i ∈ S, p i ∈ S.image p := fun i hi => mem_image_of_mem p hi
  rw [← sum_fiberwise_of_maps_to ha,← sum_fiberwise_of_maps_to ha
    (fun i => cut (root i) r n (mixed (f i)) S)]
  refine sum_congr rfl ?_
  intro K hK
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hK
  have he : S.filter (fun j => p j = p i) = p i := root_fiber hr hi
  rw [he]
  by_cases h : n ≤ (p i).card
  · exact sum_congr rfl fun j hj => (ite_eq_left (h.trans_eq
      (congrArg card (reach_root_eq hr hi hj)).symm)).symm
  have h₀ : ∑ j ∈ p i, mixed (f j) S = 0 := by
    rw [mixed_sum]
    exact mixed_vanish _ (hz i hi (not_le.mp h))
  rw [h₀]
  exact (sum_eq_zero fun j hj => ite_eq_right fun he =>
    h (he.trans_eq (congrArg card (reach_root_eq hr hi hj)))).symm

theorem marked_sum (hr : Std.Symm r)
    (hf : ∀ j ∈ Ω, ∀ T ⊆ Ω, j ∉ T → f j T = 0)
    (hz : ∀ S ⊆ Ω, ∀ i ∈ S, (reach (root i) r S).card < n → ∀ T ⊆ S,
      ∑ j ∈ reach (root i) r S, f j T = 0) :
    ∑ i ∈ Ω, f i Ω = ∑ i ∈ Ω, subtotal (cut (root i) r n (mixed (f i))) ∅ Ω := by
  have h : ∑ i ∈ Ω, f i Ω = ∑ i ∈ Ω, subtotal (mixed (f i)) ∅ Ω :=
    sum_congr rfl fun i _ => (recover ..).symm
  rw [h]
  simp only [subtotal,empty_union]
  rw [sum_comm,sum_comm (s := Ω)]
  exact sum_congr rfl fun S hS => mark_cut hr (mem_powerset.mp hS) hf (hz S (mem_powerset.mp hS))

theorem marked_bound (hr : Std.Symm r)
    (hf : ∀ j ∈ Ω, ∀ T ⊆ Ω, j ∉ T → f j T = 0)
    (hz : ∀ S ⊆ Ω, ∀ i ∈ S, (reach (root i) r S).card < n → ∀ T ⊆ S,
      ∑ j ∈ reach (root i) r S, f j T = 0)
    (hd : ∀ i ∈ Ω, Degree (root i) r Ω C)
    (hc : ∀ i ∈ Ω, Control (mixed (f i)) Ω N C) (hN : 0 ≤ N) :
    ‖∑ i ∈ Ω, f i Ω‖ ≤ Ω.card * (9 * N / 2 ^ n) := by
  rw [marked_sum hr hf hz]
  refine (norm_sum_le ..).trans ?_
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := Ω)
    fun i hi => explore (hd i hi) (hc i hi) hN n

end Expansion
end Exciton
