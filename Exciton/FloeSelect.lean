module

public import Exciton.FloeHill

/-! Choose the common source inside the band and bound the total displaced mass. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Real
namespace Saddle
variable {H G : ℝ → ℝ} {M x y z t a b u v L r : ℝ}

def room := Set.Icc (-(1/8):ℝ) (1/8:ℝ)

theorem mem : x ∈ room ↔ |x| ≤ 1/8 := abs_le.symm

theorem small (hx : x ∈ room) : |x| ≤ 1/4 := (mem.mp hx).trans (by norm_num)

structure Stable (G : ℝ → ℝ) (M : ℝ) : Prop where
  cont : ContinuousOn G room
  grow : ∀ x ∈ room, 1/16 ≤ |x| → G 0 < G x
  curve : ∀ x t : ℝ, x ∈ room → x+t ∈ room → x-t ∈ room →
    G (x+t) + G (x-t) - 2*G x ≤ (1/2+slack)*M*t^2

def price := 2+(1/2-slack)*stride

def error := stride/100000000

theorem small_exp (ha : 0 ≤ a) (hu : a ≤ stride) :
    exp a ≤ 1 + a + 2*stride^2 := by
  have h₁ : a ≤ 1/2 := hu.trans (by norm_num [stride])
  refine (exp_bound_div_one_sub_of_interval ha (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1-a)]
  linarith only [pow_le_pow_left₀ ha hu 2,mul_le_mul_of_nonneg_left h₁ (sq_nonneg stride)]

theorem Stable.choose (h : Stable G M) (hm : 1 ≤ M) :
    ∃ x t : ℝ, 0 < t ∧ M*t^2 = stride ∧ x ∈ room ∧ x+t ∈ room ∧ x-t ∈ room ∧
      32*(exp (G (x+t)-G x) + exp (G (x-t)-G x) - price) ≤ error := by
  have h₀ := mem.mpr (by norm_num : |(0:ℝ)| ≤ 1/8)
  obtain ⟨x,hx,hg⟩ := isCompact_Icc.exists_isMinOn (show room.Nonempty from ⟨0,h₀⟩) h.cont
  have hx' : |x| < 1/16 := lt_of_not_ge fun hh => not_le.mpr (h.grow x hx hh) (hg h₀)
  let t := √(stride/M)
  have hm' : 0 < M := by linarith
  have ht : 0 < t := sqrt_pos.mpr (div_pos stride_pos hm')
  have hu : M*t^2 = stride := by
    rw [show t^2 = stride/M from sq_sqrt (div_pos stride_pos hm').le,mul_div_cancel₀ _ hm'.ne']
  have hv : t ≤ 1/16 := by
    have hk : stride ≤ (1/16:ℝ)^2 := by norm_num [stride]
    nlinarith only [hu,hk,mul_le_mul_of_nonneg_right hm (sq_nonneg t),ht]
  have hp : x+t ∈ room := mem.mpr (by linarith [abs_add_le x t,abs_of_pos ht])
  have hn : x-t ∈ room := mem.mpr (by linarith [abs_sub x t,abs_of_pos ht])
  refine ⟨x,t,ht,hu,hx,hp,hn,?_⟩
  have ha : 0 ≤ G (x+t)-G x := sub_nonneg.mpr (hg hp)
  have hb : 0 ≤ G (x-t)-G x := sub_nonneg.mpr (hg hn)
  have hh := h.curve x t hx hp hn
  rw [mul_assoc,hu] at hh
  have he : (1/2+slack)*stride ≤ stride := by norm_num [slack,stride]
  have h₁ := small_exp ha (by linarith only [hh,he,hb])
  have h₂ := small_exp hb (by linarith only [hh,he,ha])
  have h₃ : 32*(2+(1/2+slack)*stride + 4*stride^2 - price) ≤ error := by
    norm_num [error,price,stride,slack]
  linarith only [h₁,h₂,h₃,hh]

end Saddle

end Exciton.Boreas.Vortex
