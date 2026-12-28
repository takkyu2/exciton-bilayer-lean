module

public import Exciton.MeltDirection
public import Exciton.MeltSeam

/-! Use a single finite-step estimate to control every real direction. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]


open Weak
variable {S : ι → ℕ} [∀ i, NeZero (S i)] {m n : ℕ} {β U b C ξ : ℝ} {w : Edge S → ℝ}
    {ρ : ι → ℝ} {K : ι → ℝ}

open Boreas.Vortex

theorem within_unit (D : CoolingData K)
    (ht : torque N P K ρ = (1/4:ℝ)^2) (i : ι) : |ρ i| ≤ 1 := by
  have hp := D.kick_le ht i
  rw [kick,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,Nat.abs_cast] at hp
  have hh : 1 ≤ (P i:ℝ) := by exact_mod_cast Nat.succ_le_iff.mpr (NeZero.pos (P i))
  linarith [le_mul_of_one_le_left (abs_nonneg (ρ i)) hh]

theorem all_directions {w : Bond P N → ℝ} (hm : m ≤ Fintype.card (Box P N))
    (D : CoolingData K) (hβ : 0 < β)
    (hh : ∀ σ, torque N P K σ = (1/4:ℝ)^2 →
      1/(4000*β*Fintype.card (Box P N)) ≤ stiffness w m U β σ (-σ)) (ρ : ι → ℝ) :
    1/(4000*β*Fintype.card (Point P))*(∑ i, (ρ i)^2) ≤ stiffness w m U β ρ (-ρ) := by
  by_cases hz : ρ = 0
  · have he := counter_scale hm w U β ρ 0
    simpa [hz] using he.ge
  obtain ⟨c,hc,ht⟩ := torque_factor D N P hz
  have hs := hh _ ht
  rw [counter_scale hm] at hs
  have he := torque_floor D N P (c • ρ)
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum,ht] at he
  have hV : (Fintype.card (Box P N):ℝ) =
      Fintype.card (Point P)*(Fintype.card (Point N):ℝ) := by
    rw [card_box,card_point,card_point,Nat.cast_mul]
  have hm' : 0 < (Fintype.card (Point N):ℝ) := by positivity
  have hp' : 0 < (Fintype.card (Point P):ℝ) := by positivity
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hc)
  refine le_trans ?_ hs
  rw [hV]
  field_simp
  linarith only [he]

end Torus


end Exciton
