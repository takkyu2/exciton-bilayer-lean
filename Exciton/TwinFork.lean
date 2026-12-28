module

public import Exciton.TwinRings

/-! At a given radius both smaller disks are swept, or the larger union is a cut. -/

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

theorem Rings.fork (h : Rings S x y F G) (hr : Round S T (twins x y)) (m : ℕ) :
    Blocks (twins x y) (innerR m) ⊆ T ∨ Cut T (both F G (m+1)) := by
  rcases hr.2 (innerR m) with ht|ht
  · exact Or.inl ht
  right
  intro z hz i
  rcases mem_union.mp (ht hz) with hs|hs
  · exact h.cut _ z hs i
  have hu := inner_lt m
  obtain ⟨j,hj⟩ := blocks_mem.mp hs
  have h₀ := h.contains (m+1) (blocks_mem.mpr ⟨j,hj.trans (by omega)⟩)
  have h₁ := h.contains (m+1) (blocks_mem.mpr ⟨j,
    (along _ z i).1.trans ((Nat.succ_le_succ hj).trans (by omega))⟩)
  have h₂ := h.contains (m+1) (blocks_mem.mpr ⟨j,
    (back _ z i).1.trans ((Nat.succ_le_succ hj).trans (by omega))⟩)
  simp only [h₀,h₁,h₂,ite_true,and_self]

theorem Rings.step (h : Rings S x y F G) (hr : Round S T (twins x y)) (ha : rad n ≤ N a)
    (hc : Coeff A) (hq : Patch A T l) (hm : m < n) (p : Wind N) :
    part (both F G m) (cov l p) ≤ 6*part (both F G (m+1)) p +
      part (both F G (m+1)) (cov l p) / 32 := by
  have hf := h.fork hr m
  have ht := inner_lt m
  have hl : rad (m+1) ≤ N a := (rad_mono hm).trans ha
  have hp := rad_pos m
  rw [blocks_twins] at hf
  have hx : Ledge x a T (F m) (both F G (m+1)) (4*rad m) (innerR m) :=
    ⟨(h.left m).2,(ball_inc _ (by omega : innerR m + 1 ≤ rad (m+1))).trans
      ((h.left _).1.trans subset_union_left),by omega,le_rfl,by omega,
      hf.imp_left fun hu => subset_union_left.trans hu⟩
  have hy : Ledge y a T (G m) (both F G (m+1)) (4*rad m) (innerR m) :=
    ⟨(h.right m).2,(ball_inc _ (by omega : innerR m + 1 ≤ rad (m+1))).trans
      ((h.right _).1.trans subset_union_right),by omega,le_rfl,by omega,
      hf.imp_left fun hu => subset_union_right.trans hu⟩
  apply (part_union ..).trans
  linarith only [hx.step hc hq p,hy.step hc hq p]

end Exciton.Boreas
