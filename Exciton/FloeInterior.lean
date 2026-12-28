module

public import Exciton.FloeCenter

/-! All source values near the boundary have strictly greater height, uniformly in the bond configuration. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Real Glaze Knots Torus.Trails
variable {G : ℂ → (Point N → ℝ) → ℝ} {c ξ η u v : ℝ} {i₀ j₀ : Point N} {k : ℕ}
    {e f : Edge N} {A : Edge N → ℝ} {Q : ι → Arc} {p : Wind N}

variable {K₀ : Edge N → Edge N → ℝ} {D β γ : ℝ} {f₀ : ℂ → ℂ}

theorem sizeR_one (N : ι → ℕ) [∀ i, NeZero (N i)] : 1 ≤ sizeR N := by
  exact_mod_cast (Fintype.card_pos (α:=Point N))

theorem short_shift (hx : ξ ∈ Saddle.room) (hp : ξ+u ∈ Saddle.room) : |u| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (Saddle.small hx),abs_le.mp (Saddle.small hp)]

namespace Centered
variable (h : Centered G c)
include h

theorem near (hx : |ξ| ≤ 1/4) (A : Edge N → ℝ) :
    |spread G ξ A - sizeR N*ξ^2/4| ≤ 257*c*sizeR N := by
  have hu := h.toLayers.size (fun _ => ξ) (fun _ => hx) A
  unfold spread
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hu,abs_le.mp (h.close ξ hx)]

theorem up (Q : ι → Arc) (hx : ξ ∈ Saddle.room) (hh : 1/16 ≤ |ξ|) (p : Wind N) :
    fixedFee Q G ξ p - fixedFee Q G 0 p ≤ -sizeR N/10000 := by
  have hm : 0 ≤ sizeR N := by linarith only [sizeR_one N]
  have h₁ := abs_le.mp (h.near (Saddle.small hx) (radianMap N Q p))
  have h₂ := abs_le.mp (h.near (ξ:=0) (by norm_num) (radianMap N Q p))
  have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/16) hh 2
  rw [sq_abs] at hu
  unfold fixedFee
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h.small hm,mul_le_mul_of_nonneg_left hu hm,hm]

theorem ceiling (hx : ξ ∈ Saddle.room) (hp : ξ+u ∈ Saddle.room) :
    G (↑(ξ+u)) 0 + G (↑(ξ-u)) 0 - 2*G ξ 0 ≤ (1/2+Saddle.slack/2)*sizeR N*u^2 := by
  have hv : 0 ≤ sizeR N*u^2 := by unfold sizeR; positivity
  unfold Saddle.slack
  linarith only [(abs_le.mp (h.curve ξ u (Saddle.small hx) (short_shift hx hp))).2,
    mul_le_mul_of_nonneg_right h.small hv,hv]

theorem floor (Q : ι → Arc) (hx : ξ ∈ Saddle.room) (hp : ξ+u ∈ Saddle.room) (p : Wind N) :
    (1/2-Saddle.slack)*sizeR N*u^2 ≤ -fixedFee Q G (ξ+u) p + -fixedFee Q G (ξ-u) p -
      2*(-fixedFee Q G ξ p) := by
  have hv : 0 ≤ sizeR N*u^2 := by unfold sizeR; positivity
  have ha := h.round.total_cost h.pos.le (Saddle.small hx) (short_shift hx hp) (radianMap N Q p)
  have he := h.curve ξ u (Saddle.small hx) (short_shift hx hp)
  have hb := mul_le_mul_of_nonneg_right h.small hv
  unfold fixedFee spread Saddle.slack sizeR
  unfold sizeR at hv he hb
  linarith only [(abs_le.mp he).1,(abs_le.mp ha).1,hb,hv]

end Centered

end Exciton.Boreas.Vortex
