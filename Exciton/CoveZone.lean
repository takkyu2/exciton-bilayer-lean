module

public import Exciton.CoveSplit

/-! Nearby shifts are admissible even in the larger balls of later remote centers. -/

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

variable {e d : ℕ} {τ : ℝ} {P : Wind N → ℂ}

variable {d₀ : I → ℕ} {f₀ : I → T₀ → ℝ}

theorem Light.off (h : Light o n α p) (hx : rad n + r + 1 < distance o x) (A : ι → ℝ) :
    p ∈ zone A (ball x r) := by
  obtain ⟨m,k,hm,hp,_⟩ := h
  have hr := rad_mono (show m ≤ n by omega)
  intro y hy
  have hz := tri o y x
  rw [rev y x] at hz
  have := mem_ball.mp hy
  have he (i : ι) := hp (y+Torus.unit N i) (by have := (along o y i).2; omega)
  have ht := hp y (by omega)
  simp [ClosedAt,fd,mainCol,he,ht]

theorem gap_doubles (hm : m < n) : 4*gap m ≤ gap n := by
  apply le_trans _ (gap_mono hm)
  change 4*gap m ≤ gap (m+1)
  rw [gap,gap,pow_succ _ m,rad_succ]
  linarith only [show 0 ≤ 2^m*rad m by positivity]

omit [DecidableEq I] [Fintype I] in
theorem later_remote (i : Nearby c d₀ x y)
    (j : Remote c d₀ x y) (h : d₀ i.val < d₀ j.val) :
    rad (clock (d₀ i.val)) + rad (clock (d₀ j.val)) + 1 < distance (c i.val) (c j.val) := by
  have hu := gap_big (clock (d₀ i.val))
  have hv := gap_big (clock (d₀ j.val))
  have hp := rad_pos (clock (d₀ j.val))
  have hg := gap_doubles (clock_strict h)
  have hj := j.property
  have hi := i.property
  unfold nearRow at hi hj
  push Not at hj
  have hx := tri (c j.val) (c i.val) x
  have hy := tri (c j.val) (c i.val) y
  rw [rev (c j.val) (c i.val)] at hx hy
  omega

omit [DecidableEq I] [Fintype I] in
theorem Waves.simultaneous (g : Waves A a c d₀ V) (hi : i₀ ≠ j₀)
    (he : d₀ i₀ ≤ d₀ j₀) (s t : T₀) (ht : V j₀ t = 0) :
    V j₀ s ∈ zone A (ball (c i₀) (rad (clock (d₀ i₀)))) := by
  rcases he.eq_or_lt with hh|hh
  · have hq := g.light j₀ s t
    rw [ht,sub_zero,← hh] at hq
    have hs := g.apart _ _ hi he
    rw [rev] at hs
    apply hq.off
    have := gap_big (clock (d₀ i₀))
    have := rad_pos (clock (d₀ i₀))
    omega
  exact g.closed _ _ hh s

end Exciton.Boreas
