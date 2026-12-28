module

public import Exciton.ThawCompare

/-! Combine a leading quadratic action with the projected microscopic correction. -/

@[expose] public section
noncomputable section
open Finset
open scoped ComplexConjugate ComplexOrder
namespace Exciton.Glide
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

open Real
variable {S C e v l t p q s d : ℝ}

variable {J B A : ℝ → ℝ} {L : ℝ}

structure QuadraticAt (A : ℝ → ℝ) (L C r : ℝ) : Prop where
  size : |C| ≤ 1/32
  small : |r*L| ≤ 1/10^5
  err : ∀ t : ℝ, |t| ≤ 1 → |A t-A 0-t*L-t^2*C| ≤ t^2/10^10

def shiftLog (A J : ℝ → ℝ) (t : ℝ) := (A t+J t)-(A 0+J 0)

namespace Reading
variable (H : Reading J B r) (D : QuadraticAt A L C r)
include H D

theorem broad_steps :
    C+(L+(B 1-B 0))-1/10^8 ≤ shiftLog A B 1 ∧
    C-(L+(B 1-B 0))-1/10^8 ≤ shiftLog A B (-1) := by
  unfold shiftLog
  constructor <;> linarith only [abs_le.mp (D.err 1 (by norm_num)),abs_le.mp (D.err (-1) (by norm_num)),
    abs_le.mp H.wide]

theorem even_part (hr : 0 < r) (hs : r ≤ 1/1000) :
    |(shiftLog A J r+shiftLog A J (-r))/2 - C*r^2| ≤ r^2/10^7 := by
  have hh : |r| ≤ 1 := by rw [abs_of_pos hr]; linarith
  unfold shiftLog
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (D.err r hh),abs_le.mp (D.err (-r) (by rwa [abs_neg])),
    abs_le.mp H.second,sq_nonneg r]

theorem odd_part (hr : 0 < r) (hs : r ≤ 1/1000) :
    |(shiftLog A J r-shiftLog A J (-r))/2 - r*(L+(B 1-B 0))| ≤ r/10000 := by
  have hh : |r| ≤ 1 := by rw [abs_of_pos hr]; linarith
  unfold shiftLog
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (D.err r hh),abs_le.mp (D.err (-r) (by rwa [abs_neg])),
    abs_le.mp H.second,abs_le.mp H.match_up,hr,mul_le_mul_of_nonneg_left hs hr.le]

theorem odd_small (hr : 0 < r) (hs : r ≤ 1/1000) :
    |(shiftLog A J r-shiftLog A J (-r))/2| ≤ 1/1000 := by
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (H.odd_part D hr hs),abs_le.mp D.small,abs_le.mp H.small,
    abs_le.mp H.match_up,hs]

theorem compare (hr : 0 < r) (hs : r ≤ 1/1000) :
    exp (A r+J r)+exp (A (-r)+J (-r))-(2-r^2/1000)*exp (A 0+J 0) ≤
      1.051*r^2*(exp (A 1+B 1)+exp (A (-1)+B (-1))-(2-1/130)*exp (A 0+B 0)) := by
  have ht : |A 0+J 0-(A 0+B 0)| ≤ 1/10^10 := by rw [add_sub_add_left_eq_sub]; exact H.origin
  have hh := compare_exp hs D.size (H.even_part D hr hs) (H.odd_small D hr hs)
    (H.odd_part D hr hs) (H.broad_steps D).1 (H.broad_steps D).2 ht
  simpa only [shiftLog,show ∀ a b : ℝ, a+(b-a)=b from fun _ _ => by ring] using hh

end Reading

end Exciton.Glide
