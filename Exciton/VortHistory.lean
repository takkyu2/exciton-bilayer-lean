module

public import Exciton.VortAccount

/-! The history carries no energy assumptions. Its last merge clock, length and operation count determine a uniform bound. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


variable {b : ι → Point N → ℝ} {q : Faces N}

variable {p : Faces N} {B k k' l' t' m' : ℕ}

inductive History (B : ℕ) : ℕ → Finset (Point N) → Faces N → ℕ → ℕ → ℕ → ℕ → Prop where
  | seed {x : Point N} {q : Faces N} {m : ℕ} (hs : onSites q {x}) (hm : 1 ≤ m) :
      History B 0 {x} q m 0 0 0
  | flip {n m t l k : ℕ} {X : Finset (Point N)} {q : Faces N} (a : History B n X q m t l k) :
      History B n X (-q) m t l k
  | fuse {n m t l k m' t' l' k' : ℕ} {X Y : Finset (Point N)} {q p : Faces N}
      (a : History B n X q m t l k) (b : History B n Y p m' t' l' k')
      (hd : apart X Y (3*(scale n-1))) (hm : meet X Y (256*scale n)) :
      History B n (X ∪ Y) (q+p) (m+m') n (l+l'+512*scale n) (k+k'+1)
  | wait {n m t l k : ℕ} {X Z : Finset (Point N)} {q : Faces N} (a : History B n X q m t l k)
      (hz : sparse Z (scale n)) (hc : closeTo Z X (scale n))
      (hg : due B n t m → ¬ neutral q) :
      History B (n+1) X q m t l (k+Z.card)

theorem History.account (h : History B n X q m t l k) (hd : Fintype.card ι ≤ 3)
    (hb : 32 ≤ B) : Account B n X q m t l k := by
  induction h with
  | seed hs hm => exact .start B _ hs hm
  | flip _ ih => exact ih.neg
  | fuse _ _ h₁ h₂ ih ih' => exact ih.join ih' h₁ h₂
  | wait _ h₁ h₂ hh ih => exact ih.advance hd hb h₁ h₂ hh

theorem History.charge (h : History B n X q m t l k) (hd : Fintype.card ι ≤ 3)
    (hb : 32 ≤ B) (hz : sparse Z (scale n)) (hc : closeTo Z X (scale n))
    (he : realizes b q univ) :
    (↑(k+Z.card : ℕ):ℝ) / 1027^3 + n + 1025 ≤
      m * (1028 + 2*(B:ℝ)) + 968 * ∑ x, strength b x := by
  have ha := h.account hd hb
  have hu := ha.bound b (he.mono (subset_univ _))
  have ht := ha.route.neighbours hz (scale_pos _) hd hc
  have hp : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  have hw : (Z.card:ℝ)/1027^3 ≤ (l:ℝ)/scale n + 1 := by
    have hh : (↑(l/scale n):ℝ) ≤ (l:ℝ)/scale n := by
      rw [le_div_iff₀ hp]; exact_mod_cast Nat.div_mul_le_self l (scale n)
    rw [div_le_iff₀ (by positivity)]
    exact le_trans (by exact_mod_cast ht : (Z.card:ℝ) ≤ (↑(l/scale n)+1) * 1027^3)
      (by gcongr)
  refine le_trans ?_ (hu.trans (add_le_add (credit_le ..)
    (mul_le_mul_of_nonneg_left (cost_mono b (subset_univ _)) (by norm_num))))
  simp only [bill,age,Nat.cast_add,add_div]
  linarith only [hw,show (0:ℝ) ≤ l / (scale n:ℝ) by positivity,
    Nat.cast_nonneg (α:=ℝ) (3*t-2*n)]

end Exciton.Boreas.Vortex
