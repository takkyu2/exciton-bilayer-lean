module

public import Exciton.BeaconSpec
public import Exciton.BeaconPeak
public import Exciton.BeaconSum
public import Exciton.MatchSides

/-! Spectral lower bounds for both dimensions at the same temperature, filling and hopping pattern. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]


variable {w : Edge P → ℝ} {U v B b c j k α η g : ℝ} {l m : ℕ} [NeZero l]

omit [DecidableEq ι] in
theorem planar_diameter (hd : Fintype.card ι = 2) (o t : Point (fun _ : ι => l)) :
    (distance o t:ℝ) ≤ 2*(l:ℝ) := by
  have hh : distance o t ≤ 2*l := by
    calc
      _ ≤ ∑ _ : ι, l := sum_le_sum fun i _ =>
        (min_le_left _ _).trans (ZMod.val_lt _).le
      _ = 2*l := by simp [hd]
  exact_mod_cast hh

theorem mode_box (hu : 0 < U) (hc : 0 < c) (hg : 0 < g) (hl : 3 ≤ l) (i : ι)
    (hm : m ≤ Fintype.card (Box P (fun _ => l)))
    (h : BrightBox P w U v B b c j l m)
    (p : Fintype.card ι = 2 → PlanarBox P w U v B b k α η g l m) :
    ModeBox P w U v B b c g l m := by
  intro β hp ha C
  let N := fun _ : ι => l
  have hs (i : ι) : 3 ≤ P i * l := hl.trans (Nat.le_mul_of_pos_left _ (NeZero.pos (P i)))
  have hpr := Torus.proper hs (repeatCell P N w)
  have hh : (Matrix.of C).IsHermitian := hermitian_pairs hpr hm hu.le hp.le
  have hf (x y : Box P N) : 0 ≤ (C x y).re := (G_real hpr hm hu.le hp.le 0 x y).2
  constructor
  · intro hd
    have hv : 2 ≤ Fintype.card (Box P N) :=
      (show 2 ≤ 3 by decide).trans ((hs i).trans (enough_cells (N:=fun i => P i * l) i))
    exact ModeFloor.of_sum hh (off_diagonal_sum (fun x y => (C x y).re) hv hc.le hf
      (h.2 hd β hp ha))
  intro hd
  have hv : 2 ≤ Fintype.card (Point N) :=
    (show 2 ≤ 3 by decide).trans (hl.trans (enough_cells (N:=N) i))
  let R := (1+2*(l:ℝ))^(1/100000000:ℝ)
  have hr : 0 < R := by unfold R; positivity
  refine ModeFloor.of_sum hh (le_trans ?_ (off_cell_sum (cell P N) (fun x y => (C x y).re)
    hv (div_nonneg hg.le hr.le) hf ?_))
  · have he : (Fintype.card (Box P N):ℝ) =
        (Fintype.card (Point P):ℝ) * Fintype.card (Point N) := by
      rw [card_box,card_point,card_point,Nat.cast_mul]
    change g / (2*(Fintype.card (Point P):ℝ)^2 * R) * (Fintype.card (Box P N):ℝ)^2 ≤ _
    rw [he]
    have ht : 0 < (Fintype.card (Point P):ℝ) := by positivity
    apply le_of_eq
    field_simp
  intro o t ho
  obtain ⟨x,y,hx,hy,hxy⟩ := (p hd β hp ha).2 o t ho
  exact ⟨x,y,hx,hy,(div_le_div_of_nonneg_left hg.le (by positivity)
    (Real.rpow_le_rpow (by positivity) (add_le_add_right (planar_diameter hd o t) _)
      (by norm_num))).trans hxy⟩

end Torus


end Exciton
