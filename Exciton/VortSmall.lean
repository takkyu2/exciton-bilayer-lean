module

public import Exciton.VortClass

/-! Uniform compact lift of a neutral current in dimensions two and three. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

variable {a k : ι} {q : Faces N} {b b' : ι → Point N → ℝ} {w : ℕ}


theorem Localized.boxed {u : Lines N} (h : Localized X q m u)
    (hm : m ≤ 2^n) (hs : X ⊆ ball o (2^n)) (k : ι) :
    boxed o (10*2^n) (castLines u k) := by
  intro x a hx
  have hp : 0 < (2:ℕ)^n := by positivity
  rw [castLines,h.holds,Int.cast_zero]
  intro he
  obtain ⟨y,hy,hd⟩ := collar_iff.mp he
  have hu := mem_ball.mp (hs hy)
  have ht := (mem_filter.mp (axis_band (tri o y x) a)).2
  omega

def budget (m n : ℕ) : ℝ := 10000*((m:ℝ)+1)^6*((n:ℝ)+1)^2

theorem small_lift (hd : 2 ≤ Fintype.card ι) (hd' : Fintype.card ι ≤ 3)
    (hf : fits N (10*2^n)) (hs : X ⊆ ball o (2^n)) (hm : X.card ≤ m)
    (he : m ≤ 2^n) (hq : mag q ≤ m) (hp : onSites q X) (hc : Cycle q) (hn : neutral q) :
    ∃ b : Edges N, represents q b ∧ (∀ k, boxed o (10*2^n) (b k)) ∧ cost b univ ≤ budget m n := by
  have hr : 0 < (2:ℕ)^n := by positivity
  rcases (show Fintype.card ι = 2 ∨ Fintype.card ι = 3 by omega) with h|h
  · obtain ⟨b,hb,hs',hb'⟩ := two_local h (hf.mono (by omega)) hs hm hq hp hc hn
    refine ⟨b,hb.represents hc hn (hp.mono hs).boxed hd (by omega) hf hs',hs',hb'.trans ?_⟩
    have hu : (m:ℝ)^2 ≤ ((m:ℝ)+1)^6 := by
      refine le_trans (b:=((m:ℝ)+1)^2) (by gcongr; linarith) ?_
      exact pow_le_pow_right₀ (by simp) (by decide)
    rw [budget,mul_comm _ (5000:ℝ),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) hu (by positivity) (by norm_num))
      (sq_nonneg _)
  obtain ⟨u,hu⟩ := three_local h (hf.mono (by omega)) hm hp hc
  refine ⟨castLines u,hu.exact_curl ▸ represents.int u,hu.boxed he hs,
    (hu.cost_le h.le hm hq).trans ?_⟩
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp))

end Exciton.Boreas.Vortex
