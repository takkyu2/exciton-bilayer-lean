module

public import Exciton.RidgeOrder
public import Exciton.RidgeFork

/-! Every intermediate radius satisfies the hypotheses for the weighted Gaussian sweep. -/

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


theorem Band.stack (h : Band (c i₀) F) (hc : Separated c n) (ha : rad n ≤ N a)
    (hr : Round S T c) (hf : ∀ j, Cut S (F j)) : Stack (c i₀) a T F n := by
  intro m hm
  refine ⟨_,_,h.ledge ha hm ?_⟩
  rcases hr.2 (innerR m) with ht|ht
  · exact Or.inl ((one_block _ _ _).trans ht)
  right
  intro x hx i
  rcases mem_union.mp (ht hx) with hs|hs
  · exact hf _ x hs i
  obtain ⟨j,hj⟩ := blocks_mem.mp hs
  have he := h.safePair hc hm hj ((along _ _ i).1.trans (Nat.succ_le_succ hj))
  have ht' := h.safePair hc hm hj ((back _ _ i).1.trans (Nat.succ_le_succ hj))
  simp only [← he,← ht',and_self]

theorem March.progress (h : March A S c (rad n) l b)
    (hc : Separated c n) (ha : rad n ≤ N a) (hs : Stamp S π₀ n Y₀)
    (hi : c i₀ ∈ Y₀) (hu : Flat (S ∪ Blocks c (rad n)) u) :
    Progress (c i₀) a (masks π₀ (c i₀)) n A u l b := by
  intro t v he
  obtain ⟨T,hq,hr,hf⟩ := h.2 _ _ he
  exact ⟨T,hq,(hs.band hi).stack hc ha hr (hs.same.cut _),hu.mono hf⟩

theorem nest_final (ha : rad n ≤ N a)
    (hs : Stamp S π₀ n Y₀) (hi : c i₀ ∈ Y₀) :
    Nest (c i₀) a (S ∪ Blocks c (rad n)) (masks π₀ (c i₀)) n :=
  (hs.band hi).nest ha ((one_block c _ _).trans subset_union_right)

end Exciton.Boreas
