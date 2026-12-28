module

public import Exciton.VortRough

/-! Choose the integer stopping offset from the smallest one-bond depth. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

open Real Solis
variable {D R Λ : ℝ} {A : ι → ℝ}

variable {Q : ι → Arc} {B : ℕ} {α : ℝ} {φ : Wind N → ℝ} {p : Wind N}

open Filter
variable {d k : ℝ} {K : ι → ℝ}

def cutoff (n : ℕ) := 2100000*(n+1)
def penalty (n : ℕ) : ℝ := 10^14*((cutoff n:ℝ)+1)

theorem cutoff_clock (n : ℕ) : generation (cutoff n) = 1000*(n+1) := by
  unfold generation cutoff
  omega

theorem period_large (hd : 1 ≤ d) : d ≤ Solis.period (d^8) := by
  have hh : d ≤ d^8 := by simpa using pow_le_pow_right₀ hd (by decide : 1 ≤ 8)
  exact hh.trans (le_mul_of_one_le_left (zero_le_one.trans (hd.trans hh))
    (by linarith only [Real.pi_gt_three]))

theorem cutoff_ceiling (hd : 0 ≤ d) (hh : d ≤ 10^21*((n:ℝ)+1)) :
    10000 * Solis.period (d^8) ≤ (2:ℝ)^generation (cutoff n) := by
  have hn : (n:ℝ)+1 ≤ (2:ℝ)^n := by exact_mod_cast Nat.lt_two_pow_self (n:=n)
  have hu : d ≤ (2:ℝ)^(70+n) := by
    rw [pow_add]
    exact hh.trans (mul_le_mul (by norm_num) hn (by positivity) (by positivity))
  calc
    _ ≤ 2^17 * ((2:ℝ)^(70+n))^8 := by
      rw [Solis.period,← mul_assoc]
      exact mul_le_mul (by linarith only [Real.pi_le_four]) (pow_le_pow_left₀ hd hu 8)
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← pow_mul,← pow_add,cutoff_clock]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem choose_offset (hd : 10^21 ≤ d) :
    ∃ n, Cold (cutoff n) (penalty n) (10000 * Solis.period (d^8)) (Solis.period (d^8)) ∧
      penalty n ≤ 3*d/4 := by
  let n := ⌊d / 10^21⌋₊
  have hl : 10^21*(n:ℝ) ≤ d := by
    have hu := (le_div_iff₀ (by norm_num : (0:ℝ) < 10^21)).mp
      (Nat.floor_le (show 0 ≤ d/10^21 by linarith))
    rwa [mul_comm] at hu
  have hu : d ≤ 10^21*((n:ℝ)+1) := by
    have hh := Nat.lt_floor_add_one (d/(10:ℝ)^21)
    change d / 10^21 < n + (1:ℝ) at hh
    linarith
  have hp := period_large (show 1 ≤ d by linarith)
  have hr : 0 < Solis.period (d^8) := lt_of_lt_of_le (by linarith) hp
  have hb := cutoff_ceiling (by linarith) hu
  have he : 10^14*((cutoff n:ℝ)+1) ≤ 3*d/4 := by
    simp only [cutoff,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    linarith only [hl,hd]
  have hs : 10^22*((cutoff n:ℝ)+1) ≤ Solis.period (d^8)^2 := by
    have ht := mul_le_mul_of_nonneg_right hd (show 0 ≤ d by linarith)
    exact le_trans (by linarith only [he,ht,hd] : _ ≤ d^2)
      (pow_le_pow_left₀ (by linarith) hp 2)
  exact ⟨n,⟨⟨by unfold cutoff; omega,hr,hs,le_rfl⟩,by unfold cutoff; omega,
    (by linarith only [hr,hb]),hb⟩,he⟩

end Exciton.Boreas.Vortex
