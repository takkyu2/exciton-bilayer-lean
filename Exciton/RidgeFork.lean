module

public import Exciton.RidgeBand
public import Exciton.RidgeMerge

/-! At a partial radius either the harmonic interior is available or the next mask commutes. -/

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


def innerR (m : ℕ) := jump * (4*rad m)

theorem inner_lt (m : ℕ) : innerR m + 2 ≤ rad (m+1) := by
  rw [rad_succ,innerR]
  unfold jump
  have := rad_pos m
  omega

theorem Band.ledge (h : Band o F) (ha : rad n ≤ N a) (hm : m < n)
    (hf : ball o (innerR m) ⊆ S ∨ Cut S (F (m+1))) :
    Ledge o a S (F m) (F (m+1)) (4 * rad m) (innerR m) := by
  have hr := inner_lt m
  have ht : rad (m+1) ≤ rad n := rad_mono hm
  have := rad_pos m
  exact ⟨(h m).2,(ball_inc _ (by omega)).trans (h (m+1)).1,by omega,le_rfl,by omega,hf⟩

theorem Band.nest (h : Band o F) (ha : rad n ≤ N a) (hs : ball o (rad n) ⊆ S) :
    Nest o a S F n := by
  intro m hm
  have hr := inner_lt m
  have ht : rad (m+1) ≤ rad n := rad_mono hm
  have hf : ball o (innerR m) ⊆ S := (ball_inc _ (by omega)).trans hs
  exact ⟨_,_,h.ledge ha hm (Or.inl hf),hf⟩

omit [Fintype I] in
theorem Band.safePair (h : Band (c i₀) F) (hc : Separated c n) (hm : m < n)
    (hx : distance (c j₀) x ≤ innerR m) (hy : distance (c j₀) y ≤ innerR m + 1) :
    (x ∈ F (m+1) ↔ y ∈ F (m+1)) := by
  have hr := inner_lt m
  have ht : rad (m+1) ≤ rad n := rad_mono hm
  have hh := h (m+1)
  by_cases he : i₀ = j₀
  · subst j₀
    exact iff_of_true (hh.1 (mem_ball.mpr (by omega))) (hh.1 (mem_ball.mpr (by omega)))
  have hd := (gap_big _).trans (hc _ _ he)
  have hu (z : Point N) (hz : distance (c j₀) z ≤ innerR m + 1) : z ∉ F (m+1) := by
    intro hy
    have hj := mem_ball.mp (hh.2 hy)
    have hk := tri (c i₀) z (c j₀)
    rw [rev z] at hk
    omega
  exact iff_of_false (hu x (by omega)) (hu y hy)

end Exciton.Boreas
