module

public import Exciton.FloeClip

/-! From a centered scalar bound to a rectangular difference bound at all aspect ratios. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Real
namespace Saddle
variable {H G : ℝ → ℝ} {M x y z t a b u v L r : ℝ}

def Bend (H : ℝ → ℝ) (M : ℝ) := ∀ x u, |H (x+u)+H (x-u)-2*H x| ≤ M*u^2

def rectangle (H : ℝ → ℝ) (x u v : ℝ) := H (x+v+u)-H (x+v)-(H (x+u)-H x)

theorem Bend.square (h : Bend H M) (x u v : ℝ) :
    |rectangle H x u v| ≤ M*(u^2+v^2)/2 := by
  have h₁ := h (x+(u+v)/2) ((u+v)/2)
  have h₂ := h (x+(u+v)/2) ((u-v)/2)
  rw [show x+(u+v)/2+(u+v)/2 = x+v+u by ring,add_sub_cancel_right] at h₁
  rw [show x+(u+v)/2+(u-v)/2 = x+u by ring,show x+(u+v)/2-(u-v)/2 = x+v by ring] at h₂
  rw [rectangle,abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂]

theorem Bend.wide (h : Bend H M) (hm : 0 ≤ M) (n : ℕ)
    (hv : |u| ≤ |v|) (hu : |v| ≤ 2^n*|u|) (x : ℝ) :
    |rectangle H x u v| ≤ 2*M*|u| *|v| := by
  induction n generalizing x v with
  | zero =>
    simp only [pow_zero,one_mul] at hu
    refine (h.square x u v).trans ?_
    rw [← sq_abs v,le_antisymm hu hv,← sq_abs u]
    nlinarith only [mul_nonneg hm (sq_nonneg |u|)]
  | succ n ih =>
    rcases le_total |v| (2*|u|) with hs|hs
    · refine (h.square x u v).trans ?_
      have h₁ := mul_le_mul_of_nonneg_left hv (abs_nonneg u)
      have h₂ := mul_le_mul_of_nonneg_right hs (abs_nonneg v)
      have h₃ : u^2+v^2 ≤ 4*|u| *|v| := by
        rw [← sq_abs u,← sq_abs v]
        linarith only [h₁,h₂,mul_nonneg (abs_nonneg u) (abs_nonneg v)]
      linarith only [mul_le_mul_of_nonneg_left h₃ hm]
    have he : |v/2| = |v|/2 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [pow_succ] at hu
    have ha := ih (v:=v/2) (by linarith) (by linarith)
    rw [show rectangle H x u v = rectangle H x u (v/2) + rectangle H (x+v/2) u (v/2) by
      unfold rectangle; rw [show x+v/2+v/2 = x+v by ring]; ring]
    refine (abs_add_le ..).trans ((add_le_add (ha x) (ha _)).trans ?_)
    rw [he]
    exact le_of_eq (by ring)

theorem Bend.mixed (h : Bend H M) (hm : 0 ≤ M) (x u v : ℝ) :
    |rectangle H x u v| ≤ 2*M*|u| *|v| := by
  have h₀ (a b : ℝ) (ha : |a| ≤ |b|) :
      |rectangle H x a b| ≤ 2*M*|a| *|b| := by
    by_cases hz : a = 0
    · simp [hz,rectangle]
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (|b|/|a|) (by norm_num : (1:ℝ)<2)
    exact h.wide hm n ha ((div_lt_iff₀ (abs_pos.mpr hz)).mp hn).le x
  rcases le_total |u| |v| with hu|hu
  · exact h₀ u v hu
  rw [show rectangle H x u v = rectangle H x v u by unfold rectangle; rw [add_right_comm x u v]; ring,
    mul_right_comm]
  exact h₀ v u hu

end Saddle

end Exciton.Boreas.Vortex
