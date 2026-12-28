module

public import Exciton.VortTime

/-! Amortization of contact fees and tour lengths, including arbitrarily many fusions at one stage. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


variable {B k k' l' : ℕ}

def bill (n t l k : ℕ) : ℝ :=
  (k:ℝ) / 1027^3 + 2*((l:ℝ) / scale n) + age n t + 1026

def credit (B n m : ℕ) : ℝ := (m:ℝ)*(1026+2*tariff B n)

theorem credit_add (B n m m' : ℕ) :
    credit B n (m + m') = credit B n m + credit B n m' := by
  rw [credit,credit,credit,Nat.cast_add,add_mul]

theorem bill_one (B : ℕ) (hm : 1 ≤ m) : bill 0 0 0 0 ≤ credit B 0 m := by
  norm_num [bill,age,credit,tariff]
  exact hm

theorem bill_min (n t l k : ℕ) :
    (k:ℝ) / 1027^3 + n + 1026 ≤ bill n t l k := by
  rw [bill,age,Nat.cast_add]
  linarith only [show (0:ℝ) ≤ l / (scale n:ℝ) by positivity,
    Nat.cast_nonneg (α:=ℝ) (3*t-2*n)]

theorem bill_join (n t s l l' k k' : ℕ) :
    bill n n (l+l'+512*scale n) (k+k'+1) ≤ bill n t l k + bill n s l' k' := by
  have h : (age n n : ℝ) ≤ age n t + age n s := by exact_mod_cast age_join n t s
  have hp : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have he : (512:ℝ)*scale n/scale n = 512 := mul_div_cancel_right₀ _ hp.ne'
  simp only [bill,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,add_div,he]
  linarith only [h]

theorem bill_move (h : k' ≤ (l / scale n + 1) * 1027^3) :
    bill (n+1) t l (k+k') ≤ bill n t l k + 1 + age (n+1) t - age n t := by
  have hp : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have hc : (k':ℝ) / 1027^3 ≤ (l:ℝ)/scale n + 1 := by
    have hh : (↑(l/scale n):ℝ) ≤ (l:ℝ)/scale n := by
      rw [le_div_iff₀ hp]; exact_mod_cast Nat.div_mul_le_self l (scale n)
    rw [div_le_iff₀ (by positivity)]
    exact le_trans (by exact_mod_cast h : (k':ℝ) ≤ (↑(l/scale n)+1) * 1027^3)
      (by gcongr)
  have he : (l:ℝ)/(16*scale n) = ((l:ℝ)/scale n)/16 := by rw [div_div,mul_comm]
  rw [bill,bill,scale_succ,Nat.cast_mul,Nat.cast_ofNat,he,Nat.cast_add,add_div]
  linarith only [hc,show (0:ℝ) ≤ l / (scale n:ℝ) by positivity]

theorem bill_next {E F : ℝ} (hm : 1 ≤ m) (h : k' ≤ (l / scale n + 1) * 1027^3)
    (hc : bill n t l k ≤ credit B n m + 968*E) (he : E ≤ F)
    (hg : due B n t m → 484*E + 1 ≤ 484*F) :
    bill (n+1) t l (k+k') ≤ credit B (n+1) m + 968*F := by
  have hd := bill_move (k:=k) (t:=t) h
  unfold credit at *
  by_cases hy : due B n t m
  · have ht : (age (n+1) t:ℝ) ≤ age n t + 1 := by
      exact_mod_cast (show age (n+1) t ≤ age n t + 1 by unfold age; omega)
    linarith only [ht,hd,hc,hg hy,mul_le_mul_of_nonneg_left (tariff_mono B n)
      (Nat.cast_nonneg (α:=ℝ) m)]
  linarith only [hd,hc,he,clock_pay hm hy]

theorem credit_le (B n m : ℕ) : credit B n m ≤ m*(1028+2*(B:ℝ)) := by
  unfold credit
  exact mul_le_mul_of_nonneg_left (by linarith only [tariff_top B n]) (by positivity)

end Exciton.Boreas.Vortex
