module

public import Exciton.VortClock

/-! The last stage leaves room for all stopped groups on equal or comparable tori. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

variable {B k : ℕ} {D R Λ : ℝ} {A : ι → ℝ} {P : Packet N}


def regular (N : ι → ℕ) := ∀ i, (∑ j, N j) ≤ 3*N i

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem regular_uniform (hd : Fintype.card ι ≤ 3) (he : ∀ i, N i = k) : regular N := by
  intro i
  simp only [he,sum_const,card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_right k hd

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem regular.reserve (hr : regular N) (hs : n < lastStage N) (i : ι) :
    80*scale n < N i := by
  have he := before_last hs
  have hh := hr i
  omega

theorem outer_radius (hn : 2100000 ≤ n) :
    rad (clock (generation n)) + 1 ≤ scale n := by
  have hp := rad_pos (clock (generation n))
  have hh := (gap_big _).trans (gap_scale hn)
  omega

theorem small_radius (hn : 2100000 ≤ n) :
    30*2^(3*n) ≤ scale n :=
  (hold_radius hn).trans ((rad_mono (show 110*generation n ≤ clock (generation n) by
    unfold clock; omega)).trans (Nat.le_of_succ_le (outer_radius hn)))

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem regular.fits (hr : regular N) (hs : n < lastStage N) (hn : 2100000 ≤ n) :
    fits N (10 * 2^(3*n)) := by
  intro i
  have := hr.reserve hs i
  have := small_radius hn
  have := scale_pos n
  omega

theorem Good.radius (h : Good B n D R P) (hd : Fintype.card ι ≤ 3) (hb : 2100000 ≤ B)
    (hr : P.ready B n) (ho : o ∈ P.sites) : P.sites ⊆ ball o (2^(3*n)) := by
  have ha := h.history.account hd (by omega)
  exact fun _ hx => mem_ball.mpr ((ha.route.diam ho hx).trans (ha.length.small hr.1 hb))

theorem Good.small (h : Good B n D R P) (hd : 2 ≤ Fintype.card ι) (hd' : Fintype.card ι ≤ 3)
    (hb : 2100000 ≤ B) (hr : P.ready B n) (ho : o ∈ P.sites) (hc : Cycle P.val.1)
    (hw : regular N) (hs : n < lastStage N) :
    ∃ b : Edges N, represents P.val.1 b ∧ (∀ k, boxed o (10*2^(3*n)) (b k)) ∧
      cost b univ ≤ budget P.mass (3*n) :=
  small_lift hd hd' (hw.fits hs (hb.trans hr.1.1)) (h.radius hd' hb hr ho)
    h.history.card (mass_radius hr.1 hb) (by rw [h.exact_mass]; omega) h.cover hc hr.2

end Exciton.Boreas.Vortex
