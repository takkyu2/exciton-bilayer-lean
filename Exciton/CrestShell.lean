module

public import Exciton.CrestSlope
public import Exciton.CrestAngle

/-! Control of a single term and its mixed source-angle variation. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Knots

variable {I : Type} [DecidableEq I] {F : (I → ℝ) → ℝ} {K : I → I → ℝ}

variable [Fintype I] {x y u v a b : I → ℝ} {c d : ℝ} {S : Finset I}

open Glide
variable {G : ℂ → (I → ℝ) → ℝ} {l : I → I → ℕ} {i : I} {k : ℕ}
   {ρ ξ η : ℝ}

structure Shell (c : ℝ) (G : ℂ → (I → ℝ) → ℝ) : Prop where
  pos : 0 < c
  disc : ∀ t, DiscReal (fun z => G z t)
  small : ∀ z, ‖z‖ ≤ 2 → ∀ t, |G z t| ≤ 2*c
  flat : ∀ z, ‖z‖ ≤ 2 → FlatBound (G z) (fun _ _ => 128*c)

omit [Fintype I] in
theorem Shell.lip (hg : Shell c G) (hξ : |ξ| ≤ 1/4) (hη : |η| ≤ 1/4) (t : I → ℝ) :
    |G η t - G ξ t| ≤ 8*c*|η-ξ| :=
  ((hg.disc t).lip (fun _ hz => hg.small _ hz t) (by linarith [hg.pos]) hξ hη).trans_eq
    (by ring)

omit [Fintype I] in
theorem Shell.bend (hg : Shell c G) (hξ : |ξ| ≤ 1/4) (hρ : |ρ| ≤ 1) (t : I → ℝ) :
    |G (↑(ξ+ρ)) t + G (↑(ξ-ρ)) t - 2*G ξ t| ≤ 128*c*ρ^2 :=
  ((hg.disc t).curve (fun _ hz => hg.small _ hz t) (by linarith [hg.pos]) hξ hρ).trans_eq
    (by ring)

theorem Shell.mixed (hg : Shell c G) (hξ : |ξ| ≤ 1/4) (hη : |η| ≤ 1/4)
    (t u : I → ℝ) :
    |(G η (t+u)-G η t) - (G ξ (t+u)-G ξ t)| ≤ 1040*c*(∑ i, |u i|)*|η-ξ| := by
  by_cases he : u = 0
  · simp [he]
  have ha : 0 < ∑ i, |u i| := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp he
    exact (abs_pos.mpr hj).trans_le (single_le_sum (f:=fun i => |u i|)
      (fun _ _ => abs_nonneg _) (mem_univ j))
  have hp := hg.pos
  have h₁ := (hg.disc (t+u)).sub (hg.disc t)
  refine (h₁.lip (b:=260*c*(∑ i, |u i|)) ?_ (by positivity) hξ hη).trans_eq (by ring)
  intro z hz
  exact ((hg.flat z hz).osc (by positivity) (by positivity) (hg.small z hz) t u).trans_eq
    (by ring)

end Knots

end Exciton
