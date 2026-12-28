module

public import Exciton.BorealInsert

/-! Spanning all sites of a finite set in stages, including every prefix of the frame. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {l m : List E}

variable {J : Type} {F₀ : J → E} {s₀ t₀ : Finset J}


variable [DecidableEq J]

def Chain (F₀ : J → E) (s₀ t₀ : Finset J) (l m : List E) :=
  Sheet F₀ t₀ (l++m) ∧ ∀ u v, m = u++v →
    ∃ s, s₀ ⊆ s ∧ s ⊆ t₀ ∧ Sheet F₀ s (l++u)

theorem Sheet.grow (h : Sheet F₀ s₀ l) (ht : s₀ ⊆ t₀) :
    ∃ m, Chain F₀ s₀ t₀ l m := by
  suffices hh : ∀ t : Finset J, ∃ m, Chain F₀ s₀ (s₀ ∪ t) l m by
    simpa only [union_eq_right.mpr ht] using hh t₀
  intro t
  induction t using Finset.induction_on with
  | empty =>
    rw [union_empty]
    refine ⟨[],by simpa using h,fun u v he => ?_⟩
    have hu := (List.append_eq_nil_iff.mp he.symm).1
    exact ⟨s₀,Subset.rfl,Subset.rfl,by simpa only [hu,List.append_nil]⟩
  | @insert i t hi ih =>
    obtain ⟨m,hf,hs⟩ := ih
    obtain ⟨b,hb,hh⟩ := hf.insert i
    rw [union_insert]
    refine ⟨m++b,by rw [← List.append_assoc]; exact hh,fun u v he => ?_⟩
    rcases List.append_eq_append_iff.mp he with ⟨w,hw,he'⟩|⟨w,hw,_⟩
    swap
    · obtain ⟨s,ha,hc,hd⟩ := hs _ _ hw
      exact ⟨s,ha,hc.trans (subset_insert ..),hd⟩
    by_cases hv : v = []
    · rw [hv,List.append_nil] at he
      exact ⟨_,(subset_union_left.trans (subset_insert i _)),Subset.rfl,
        by rw [← he,← List.append_assoc]; exact hh⟩
    have hw' : w = [] := by
      rw [he',List.length_append] at hb
      exact List.length_eq_zero_iff.mp (by have := List.length_pos_iff.mpr hv; omega)
    rw [hw',List.append_nil] at hw
    exact ⟨_,subset_union_left,subset_insert ..,by rw [hw]; exact hf⟩

end Exciton.Glaze
