module

public import Exciton.RidgeScale

/-! Collapse previously integrated stars while retaining distances to later centers. -/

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


def Same (S : Finset (Point N)) (π₀ : Point N → Point N) :=
  ∀ x ∈ S, ∀ i, π₀ (x+Torus.unit N i) = π₀ x ∧ π₀ (x-Torus.unit N i) = π₀ x

structure Stamp (S : Finset (Point N)) (π₀ : Point N → Point N) (n : ℕ)
    (Y₀ : Set (Point N)) : Prop where
  same : Same S π₀
  near : ∀ x, 100 * distance x (π₀ x) ≤ rad n
  far : ∀ y ∈ Y₀, ∀ x, 4 * distance x (π₀ x) ≤ distance y x

omit [∀ i, NeZero (N i)] in
theorem stamp_empty (Y₀ : Set (Point N)) (n : ℕ) :
    Stamp (∅ : Finset (Point N)) id n Y₀ :=
  ⟨by simp [Same],by simp,by simp⟩

omit [∀ i, NeZero (N i)] in
theorem Stamp.weaken (h : Stamp S π₀ m Y₀) (hm : m ≤ n) {Z : Set (Point N)} (hz : Z ⊆ Y₀) :
    Stamp S π₀ n Z :=
  ⟨h.same,fun x => (h.near x).trans (rad_mono hm),fun y hy => h.far y (hz hy)⟩

def merge (c : I → Point N) (n : ℕ) (x : Point N) : Point N := by
  classical
  exact if h : ∃ i, distance (c i) x ≤ 2*rad n then c h.choose else x

theorem Separated.merge_eq (h : Separated c n) (hx : distance (c i₀) x ≤ 2*rad n) :
    merge c n x = c i₀ := by
  classical
  have he : ∃ i, distance (c i) x ≤ 2*rad n := ⟨i₀,hx⟩
  rw [merge,dite_eq_left he]
  congr 1
  by_contra ht
  have hh := (h he.choose _ ht).trans (tri _ x _)
  rw [rev x] at hh
  have := he.choose_spec
  have := gap_big n
  have := rad_pos n
  omega

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem merge_info (c : I → Point N) (n : ℕ) (x : Point N) :
    merge c n x = x ∨ ∃ i, merge c n x = c i ∧ distance (c i) x ≤ 2*rad n := by
  unfold merge
  split
  · next he => exact Or.inr ⟨_,rfl,he.choose_spec⟩
  exact Or.inl rfl

end Exciton.Boreas
