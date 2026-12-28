module

public import Exciton.RidgeMark

/-! One enlargement keeps all previous equalities and separates the remaining centers. -/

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


theorem Stamp.merged (h : Stamp S π₀ n Y₀) (hc : Separated c n) (i : I)
    (hx : distance (c i) x ≤ rad n + 1) :
    merge c n (π₀ x) = c i := by
  apply hc.merge_eq
  have := h.near x
  have := tri (c i) x (π₀ x)
  have := rad_pos n
  omega

theorem Stamp.equal (h : Stamp S π₀ n Y₀) (hc : Separated c n) :
    Same (S ∪ Blocks c (rad n)) (merge c n ∘ π₀) := by
  intro x hx j
  simp only [Function.comp_apply]
  rcases mem_union.mp hx with hx|hx
  · rw [(h.same x hx j).1,(h.same x hx j).2]; exact ⟨rfl,rfl⟩
  obtain ⟨i,hi⟩ := blocks_mem.mp hx
  rw [h.merged hc i (hi.trans (Nat.le_succ _)),
    h.merged hc i ((along (c i) x j).1.trans (Nat.succ_le_succ hi)),
    h.merged hc i ((back (c i) x j).1.trans (Nat.succ_le_succ hi))]
  exact ⟨rfl,rfl⟩

theorem Stamp.up (h : Stamp S π₀ n Y₀) (hc : Separated c n)
    {Z : Set (Point N)} (hz : Z ⊆ Y₀) (hd : Clear c n Z) :
    Stamp (S ∪ Blocks c (rad n)) (merge c n ∘ π₀) (n+1) Z := by
  refine ⟨h.equal hc,fun x => ?_,fun y hy x => ?_⟩
  · rw [Function.comp_apply,rad_succ]
    have := h.near x
    rcases merge_info c n (π₀ x) with he|⟨i,he,hi⟩
    · rw [he]; omega
    rw [he]
    have ht := tri x (π₀ x) (c i)
    rw [rev (π₀ x)] at ht
    omega
  rw [Function.comp_apply]
  rcases merge_info c n (π₀ x) with he|⟨i,he,hi⟩
  · rw [he]; exact h.far y (hz hy) x
  rw [he,rev x]
  have ht := tri (c i) (π₀ x) x
  rw [rev (π₀ x)] at ht
  have := h.near x
  have := (gap_big _).trans ((hd i y hy).trans (tri _ x _))
  rw [rev y]
  omega

theorem Stamp.width (h : Stamp S π₀ n Y₀) (c : I → Point N) (x : Point N) :
    distance x (merge c n (π₀ x)) ≤ 3*rad n := by
  have := h.near x
  rcases merge_info c n (π₀ x) with he|⟨i,he,hi⟩
  · rw [he]; omega
  rw [he]
  have ht := tri x (π₀ x) (c i)
  rw [rev (π₀ x)] at ht
  omega

end Exciton.Boreas
