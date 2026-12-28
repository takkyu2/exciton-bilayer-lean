module

public import Exciton.Disk
public import Exciton.Clustering
public import Exciton.Mark

/-! Removal of a local gradient in the current sum without splitting the canonical trace. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Weak
open Expansion NormedSpace

open Classical
variable {X E Y : Type} {g : Net X E} {a : X → Y} {n : ℕ} {A B : E → ℝ}
    {Ω S T : Finset E} {i : E}

/-- The flux vanishes around loops supported on fewer than n inter-cell edges. -/
def ExactOnSmall (g : Net X E) (a : X → Y) (Ω : Finset E) (A : E → ℝ) (n : ℕ) :=
  ∀ D ⊆ Ω, D.card < n → ∃ p : Y → ℝ, ∀ j ∈ D, p (a (g.dst j)) - p (a (g.src j)) = A j

theorem exact_neg (h : ExactOnSmall g a Ω A n) : ExactOnSmall g a Ω (-A) n := by
  intro D hD hs
  obtain ⟨p,hp⟩ := h D hD hs
  exact ⟨-p,fun i hi => by rw [Pi.neg_apply,Pi.neg_apply,Pi.neg_apply,← hp i hi]; ring⟩

variable [Fintype E] [DecidableEq E]

theorem exact_reach (ha : Internal g a Ω) (hS : S ⊆ Ω) (hT : T ⊆ S)
    (hs : (reach (root i) (joins g a) S).card < n) (hex : ExactOnSmall g a Ω A n) :
    ∃ u : X → ℝ,
      (∀ j ∈ reach (root i) (joins g a) S, u (g.dst j) - u (g.src j) = A j) ∧
      ∀ j ∈ retained Ω T, j ∉ reach (root i) (joins g a) S → u (g.dst j) = u (g.src j) := by
  let D := reach (root i) (joins g a) S
  obtain ⟨p,hp⟩ := hex D (reach_sub.trans hS) hs
  let P (v : Y) := ∃ e ∈ D, touches g a v e
  let q (v : Y) : ℝ := if P v then p v else 0
  refine ⟨q ∘ a, ?_, ?_⟩
  · intro j hj
    have h₁ : P (a (g.dst j)) := ⟨j,hj,Or.inr rfl⟩
    have h₂ : P (a (g.src j)) := ⟨j,hj,Or.inl rfl⟩
    simpa only [Function.comp_apply,q,ite_eq_left h₁,ite_eq_left h₂] using hp j hj
  intro j hj hn
  rcases keep.mp hj with h|h
  · simp [ha j h]
  have h₀ (v) (hv : touches g a v j) : ¬P v := by
    rintro ⟨e,he,ht⟩
    exact hn (edge_mem he (hT h) ⟨v,ht,hv⟩)
  simp only [Function.comp_apply,q,ite_eq_right (h₀ _ (Or.inr rfl)),
    ite_eq_right (h₀ _ (Or.inl rfl))]

variable [Fintype X] [DecidableEq X]

def marked (g : Net X E) (m : ℕ) (U β : ℝ) (A B : E → ℝ) (z : ℂ) (Ω : Finset E)
    (j : E) (T : Finset E) :=
  moment Ω (matrix g m U β A B z) (bond g m β A B z)
    (fun y => y j • current g m β A B z j) (mask T)

theorem marked_zero (g : Net X E) (m : ℕ) (U β : ℝ) (A B : E → ℝ) (z : ℂ) (Ω : Finset E)
    (j : E) (_hj : j ∈ Ω) (T : Finset E) (_hT : T ⊆ Ω) (h : j ∉ T) :
    marked g m U β A B z Ω j T = 0 := by simp [marked,moment,mask,h]

theorem marked_full (g : Net X E) (m : ℕ) (U β : ℝ) (ha : Twist Ω A) (hb : Twist Ω B) (z : ℂ) :
    currentSum g m U β A B z = ∑ i ∈ Ω, marked g m U β A B z Ω i Ω := by
  have he : (∑ i ∈ Ω, current g m β A B z i) = ∑ i, current g m β A B z i :=
    sum_subset (subset_univ _) fun i _ hi => current_off g m β z (ha.1 i hi) (hb.1 i hi)
  rw [currentSum,← he,Finset.mul_sum,Matrix.trace_sum]
  apply sum_congr rfl
  intro i hi
  rw [marked,moment,active_full]
  simp [mask,hi]

theorem cancel_small (ha : Internal g a Ω) (hA : ExactOnSmall g a Ω A n)
    (hB : ExactOnSmall g a Ω B n) (m : ℕ) (U β : ℝ) (z : ℂ)
    (S : Finset E) (hS : S ⊆ Ω) (i : E) (_hi : i ∈ S)
    (hs : (reach (root i) (joins g a) S).card < n) (T : Finset E) (hT : T ⊆ S) :
    ∑ j ∈ reach (root i) (joins g a) S, marked g m U β A B z Ω j T = 0 := by
  let D := reach (root i) (joins g a) S
  obtain ⟨u,hu,hu'⟩ := exact_reach ha hS hT hs hA
  obtain ⟨v,hv,hv'⟩ := exact_reach ha hS hT hs (exact_neg hB)
  let Q := charge m u v
  let W := active Ω (matrix g m U β A B z) (bond g m β A B z) (mask T)
  have he : bracket Q W = ∑ j ∈ D, mask T j • current g m β A B z j := by
    unfold W Q
    rw [matrix_mask,map_add,charge_local,zero_add,map_sum]
    have hsub : D ∩ T ⊆ retained Ω T :=
      fun _ hj => keep.mpr (Or.inr (mem_inter.mp hj).2)
    rw [← sum_subset hsub (f := fun j => bracket (charge m u v) (bond g m β A B z j))
      (by
        intro j hj hn
        have hnD : j ∉ D := by
          intro hd
          have hjΩ := hS (reach_sub hd)
          exact hn (mem_inter.mpr ⟨hd,(keep.mp hj).resolve_left (not_not.mpr hjΩ)⟩)
        exact charge_bond_eq m β A B z (hu' j hj hnD) (hv' j hj hnD))]
    rw [← sum_subset (inter_subset_left (s₁ := D) (s₂ := T))
      (f := fun j => mask T j • current g m β A B z j)
      (fun j hj hn => by simp [mask,show j ∉ T from fun h => hn (mem_inter.mpr ⟨hj,h⟩)])]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨hd,ht⟩ := mem_inter.mp hj
    simp only [mask,ite_eq_left ht,one_smul]
    exact charge_bond g m β A B z j (hu j hd) (hv j hd)
  have hf := trace_bracket Q W
  rw [he,Finset.mul_sum,Matrix.trace_sum] at hf
  exact hf

end Weak
end Exciton
