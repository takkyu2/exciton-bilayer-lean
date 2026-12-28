module

public import Exciton.RidgeScale
public import Exciton.BorealWeight
public import Exciton.BorealChain

/-! A frame built one distance shell at a time around all centers simultaneously. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas
set_option backward.isDefEq.respectTransparency false

open Torus Glaze
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s h m n : ℕ} {A : ι → ℝ} {u v : Point N → ℝ}

variable {p q w : Wind N} {k : Slot ι} {S T : Finset (Point N)}
    {X Y Z : Wind N →ₗ[ℝ] Wind N} {l b : List (Wind N)}

variable {F : ℕ → Finset (Point N)} {α β γ : ℝ} {a : ι}

variable {I : Type} [Fintype I] {c : I → Point N} {π₀ : Point N → Point N}
    {Y₀ : Set (Point N)} {j₀ i₀ : I}


def Round (S T : Finset (Point N)) (c : I → Point N) :=
  S ⊆ T ∧ ∀ m, Blocks c m ⊆ T ∨ T ⊆ S ∪ Blocks c m

def March (A : ι → ℝ) (S : Finset (Point N)) (c : I → Point N) (r : ℕ)
    (l b : List (Wind N)) :=
  Patch A (S ∪ Blocks c r) (l++b) ∧ ∀ t v, b = t++v →
    ∃ T, Patch A T (l++t) ∧ Round S T c ∧ T ⊆ S ∪ Blocks c r

theorem round_zero (h : S ⊆ T) (h' : T ⊆ S ∪ Blocks c 0) : Round S T c :=
  ⟨h,fun _ => Or.inr (h'.trans (union_subset_union Subset.rfl (blocks_inc c (Nat.zero_le _))))⟩

theorem round_succ (h : S ∪ Blocks c r ⊆ T) (h' : T ⊆ S ∪ Blocks c (r+1)) :
    Round S T c := by
  refine ⟨subset_union_left.trans h,fun m => ?_⟩
  rcases le_or_gt m r with hm|hm
  · exact Or.inl ((blocks_inc c hm).trans (subset_union_right.trans h))
  exact Or.inr (h'.trans (union_subset_union Subset.rfl (blocks_inc c hm)))

theorem march (h : Patch A S l) (c : I → Point N) (r : ℕ) : ∃ b, March A S c r l b := by
  induction r with
  | zero =>
    obtain ⟨b,hb,ht⟩ := h.grow (t₀:=S ∪ Blocks c 0) subset_union_left
    refine ⟨b,hb,fun t v he => ?_⟩
    obtain ⟨T,h₁,h₂,h₃⟩ := ht _ _ he
    exact ⟨T,h₃,round_zero h₁ h₂,h₂⟩
  | succ r ih =>
    obtain ⟨b,hb,ht⟩ := ih
    have hs : S ∪ Blocks c r ⊆ S ∪ Blocks c (r+1) :=
      union_subset_union Subset.rfl (blocks_inc c (Nat.le_succ _))
    obtain ⟨m,hm,hv⟩ := hb.grow hs
    refine ⟨b++m,by rw [← List.append_assoc]; exact hm,fun t v he => ?_⟩
    rcases List.append_eq_append_iff.mp he with ⟨w,hw,_⟩|⟨w,hw,_⟩
    · obtain ⟨T,h₁,h₂,h₃⟩ := hv w v (List.append_cancel_left
        (show b++m = b++(w++v) by rw [he,hw,List.append_assoc]))
      exact ⟨T,by rw [hw,← List.append_assoc]; exact h₃,round_succ h₁ h₂,h₂⟩
    obtain ⟨T,h₁,h₂,h₃⟩ := ht _ _ hw
    exact ⟨T,h₁,h₂,h₃.trans hs⟩

end Exciton.Boreas
