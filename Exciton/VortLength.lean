module

public import Exciton.VortBill

/-! Size of a group at the last merge and at a stage eligible for an annular test. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


def lengthBound (m t l : ℕ) := l + 512*scale t ≤ m*(512*scale t)

theorem lengthBound.weaken (h : lengthBound m t l) (ht : t ≤ n) :
    lengthBound m n l := by
  have hp := scale_pos t
  cases m with
  | zero => unfold lengthBound at h; omega
  | succ m =>
    rw [lengthBound,Nat.succ_mul m] at h ⊢
    have hh := Nat.mul_le_mul_left m (Nat.mul_le_mul_left 512 (scale_le ht))
    omega

theorem lengthBound.join {m' t' l' : ℕ} (h : lengthBound m t l)
    (h' : lengthBound m' t' l') (ht : t ≤ n) (ht' : t' ≤ n) :
    lengthBound (m+m') n (l+l'+512*scale n) := by
  have ha := h.weaken ht
  have hb := h'.weaken ht'
  unfold lengthBound at *
  rw [Nat.add_mul]
  omega

theorem size_exp (h : 32 ≤ n) : (n+1)*(n+2)*512 ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    have he : (n+1+1)*(n+1+2)*512 ≤ (n+1)*(n+2)*512*2 := by nlinarith
    exact he.trans (Nat.mul_le_mul_right _ ih)

theorem lengthBound.fits {B : ℕ} (h : lengthBound m t l) (hd : due B n t m)
    (hb : 32 ≤ B) : l ≤ scale n := by
  obtain ⟨hx,ht,hm⟩ := hd
  have hh := (Nat.mul_le_mul_right 512 (le_of_lt hm)).trans (size_exp (hb.trans hx))
  have he : (2:ℕ)^n * scale t ≤ scale n := by
    unfold scale
    rw [show (16:ℕ) = 2^4 by decide,← pow_mul,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold lengthBound at h
  rw [← Nat.mul_assoc] at h
  exact (Nat.le_of_add_right_le h).trans ((Nat.mul_le_mul_right _ hh).trans he)

end Exciton.Boreas.Vortex
