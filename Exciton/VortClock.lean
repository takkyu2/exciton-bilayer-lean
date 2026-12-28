module

public import Exciton.VortSmall

/-! Matching two spatial scales: fusion steps and generations of separated shifts. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

variable {B k : ℕ} {D R Λ : ℝ} {A : ι → ℝ} {P : Packet N}


def generation (n : ℕ) := n / 2100

theorem generation_mono : Monotone generation := by
  intro m n h
  unfold generation
  omega

theorem time_room (hn : 2100000 ≤ n) : 1000 ≤ generation n := by unfold generation; omega

theorem mass_room (hn : 2100000 ≤ n) :
    (n+1)*(n+2) ≤ (2:ℕ)^generation n := by
  let k := generation n - 20
  have hk := time_room hn
  have ht : k+20 = generation n := by unfold k; omega
  have he : n+2 ≤ 5000*(k+1) := by unfold generation at *; omega
  have hx := size_exp (n:=k) (by omega)
  calc
    _ ≤ (5000*(k+1))*(5000*(k+2)) := Nat.mul_le_mul (by omega) (by omega)
    _ = ((k+1)*(k+2))*25000000 := by ring
    _ ≤ (k+1)*(k+2)*512 * 2^20 := by
      rw [Nat.mul_assoc _ 512]; exact Nat.mul_le_mul_left _ (by decide)
    _ ≤ 2^k * 2^20 := Nat.mul_le_mul_right _ hx
    _ = _ := by rw [← pow_add,ht]

theorem due.room (h : due B n t m) (hb : 2100000 ≤ B) :
    m+1 ≤ (2:ℕ)^generation n ∧ 3*n+1 ≤ (2:ℕ)^generation n := by
  have he := mass_room (hb.trans h.1)
  exact ⟨Nat.le_trans h.2.2 he,(show 3*n+1 ≤ (n+1)*(n+2) by nlinarith).trans he⟩

theorem lengthBound.small (h : lengthBound m t l) (hd : due B n t m) (hb : 2100000 ≤ B) :
    l ≤ (2:ℕ)^(3*n) := by
  have he := (hd.room hb).1
  have ht := hd.2.1
  have hn := hd.1
  have hh : generation n + 9 + 4*t ≤ 3*n := by unfold generation; omega
  unfold lengthBound scale at h
  rw [← Nat.mul_assoc] at h
  refine (Nat.le_of_add_right_le h).trans ?_
  calc
    m*512*16^t ≤ 2^generation n * 2^9 * (2^4)^t :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : m ≤ 2^generation n))
    _ = 2^(generation n + 9 + 4*t) := by rw [← pow_mul,← pow_add,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hh

theorem mass_radius (h : due B n t m) (hb : 2100000 ≤ B) : m ≤ (2:ℕ)^(3*n) :=
  le_trans (Nat.le_of_succ_le (h.room hb).1)
    (Nat.pow_le_pow_right (by decide) (by unfold generation; omega))

theorem hold_radius (hn : 2100000 ≤ n) :
    30 * 2^(3*n) ≤ rad (110*generation n) := by
  have hh : 5+3*n ≤ 59*(110*generation n) := by unfold generation; omega
  calc
    _ ≤ (2:ℕ)^5 * 2^(3*n) := Nat.mul_le_mul_right _ (by decide)
    _ = 2^(5+3*n) := by rw [pow_add]
    _ ≤ 2^(59*(110*generation n)) := Nat.pow_le_pow_right (by decide) hh
    _ ≤ rad (110*generation n) := by
      rw [pow_mul,rad]; exact Nat.pow_le_pow_left (by decide) _

theorem gap_scale (hn : 2100000 ≤ n) : gap (clock (generation n)) ≤ scale n := by
  let t := clock (generation n)
  have hh : 34+t+60*t ≤ 4*n := by
    have hg : 2100*generation n ≤ n := Nat.mul_div_le n 2100
    change 34 + 128*(generation n+1) + 60*(128*(generation n+1)) ≤ 4*n
    linarith only [hg,hn]
  calc
    gap t ≤ (2:ℕ)^34 * 2^t * (2^60)^t :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) (Nat.pow_le_pow_left (by decide) _)
    _ = 2^(34+t+60*t) := by rw [← pow_mul,← pow_add,← pow_add]
    _ ≤ 2^(4*n) := Nat.pow_le_pow_right (by decide) hh
    _ = scale n := by rw [pow_mul]; rfl

end Exciton.Boreas.Vortex
