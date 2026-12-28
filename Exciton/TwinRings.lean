module

public import Exciton.FlintTransfer

/-! Two families of nested neighborhoods with no separation required between their centers. -/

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

open Real
variable {c₀ : Point N} {f : Point N → ℝ} {G : ℕ → Finset (Point N)}

variable [DecidableEq I] {T₀ : Type} {V : I → T₀ → Wind N}
    {F₀ : I → ℕ → Finset (Point N)} {u₀ : I → Point N → ℝ}

variable {Z₁ Z₂ : Set (Point N × ℕ)} {t₀ : List (Wind N)}



variable {x₀ y₀ : Point N} {W : Finset (Point N)} {k₀ : ℕ}

def twins (x y : Point N) (b : Bool) := if b then x else y

def both (F G : ℕ → Finset (Point N)) (m : ℕ) := F m ∪ G m

theorem blocks_twins (x y : Point N) (r : ℕ) :
    Blocks (twins x y) r = ball x r ∪ ball y r := by
  ext z
  simp only [blocks_mem,mem_union,mem_ball,Bool.exists_bool,twins]
  simp [or_comm]

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem part_union (S T : Finset (Point N)) (p : Wind N) :
    part (S ∪ T) p ≤ part S p+part T p := by
  have he : part (S ∪ T) p+part (S ∩ T) p = part S p+part T p :=
    by unfold part; exact sum_union_inter
  linarith only [he,part_nn (S ∩ T) p]

theorem extra_both (F G : ℕ → Finset (Point N)) (n : ℕ) (p : Wind N) :
    extra (both F G) n p ≤ extra F n p + extra G n p := by
  induction n with
  | zero => simp [extra_zero]
  | succ n ih =>
    rw [extra_succ,extra_succ,extra_succ,both]
    linarith only [ih,part_union (F n) (G n) p]

structure Rings (S : Finset (Point N)) (x y : Point N) (F G : ℕ → Finset (Point N)) : Prop where
  left : Band x F
  right : Band y G
  cut : ∀ m, Cut S (both F G m)

theorem Rings.contains (h : Rings S x y F G) (m : ℕ) :
    Blocks (twins x y) (rad m) ⊆ both F G m := by
  rw [blocks_twins]
  exact union_subset_union (h.left _).1 (h.right _).1

theorem Rings.inside (h : Rings S x y F G) (m : ℕ) :
    both F G m ⊆ Blocks (twins x y) (4*rad m) := by
  rw [blocks_twins]
  exact union_subset_union (h.left _).2 (h.right _).2

theorem Stamp.rings (h : Stamp S π₀ k₀ Y₀) (hx : x ∈ Y₀) (hy : y ∈ Y₀) :
    Rings S x y (masks π₀ x) (masks π₀ y) := by
  refine ⟨h.band hx,h.band hy,fun m z hz i => ?_⟩
  simp only [both,mem_union,masks_mem,(h.same z hz i).1,(h.same z hz i).2,and_self]

end Exciton.Boreas
