module

public import Exciton.VortThreeCost

/-! Normalized line profiles and translation of a bound on one coordinate. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

variable {a k : ι} {q : Faces N} {b b' : ι → Point N → ℝ} {w : ℕ}


section
variable {L : ℕ} [NeZero L]

theorem band_floor (hr : r < L) : r+1 ≤ (Plane.band L r).card := by
  rw [← card_range (r+1)]
  apply card_le_card_of_injOn (fun k : ℕ => (k : ZMod L))
  · intro k hk
    exact mem_filter.mpr ⟨mem_univ _,(rad_cast k).trans (Nat.le_of_lt_succ (mem_range.mp hk))⟩
  intro a ha b hb h
  have ha' := mem_range.mp ha
  have hb' := mem_range.mp hb
  have he := congrArg ZMod.val h
  simpa only [ZMod.val_natCast_of_lt (by omega : a < L),
    ZMod.val_natCast_of_lt (by omega : b < L)] using he

theorem band_single (L : ℕ) [NeZero L] : Plane.band L 0 = {0} := by
  ext v
  have h := v.val_lt
  simp [Plane.band,Plane.rad,← ZMod.val_eq_zero]
  omega

end

def strip (y : Point N) (r : ℕ) (i : ι) (x : Point N) : ℝ :=
  if x i-y i ∈ Plane.band (N i) r then ((Plane.band (N i) r).card:ℝ)⁻¹ else 0

section
omit [Fintype ι]

omit [DecidableEq ι] in
theorem strip_nn (y : Point N) (r : ℕ) (i : ι) (x : Point N) : 0 ≤ strip y r i x := by
  unfold strip
  split <;> positivity

omit [DecidableEq ι] in
theorem strip_bound (y : Point N) (x : Point N) (h : w ≤ r+1) (hp : 0 < w)
    (hr : r < N i) : |strip y r i x| ≤ (w:ℝ)⁻¹ := by
  rw [abs_of_nonneg (strip_nn ..),strip]
  split
  · rw [← one_div,← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast h.trans (band_floor hr)
  positivity

theorem strip_total (y : Point N) (r : ℕ) (i : ι) : loopSum i (strip y r i) = fun _ => 1 := by
  let F (v : ZMod (N i)) : ℝ := if v ∈ Plane.band (N i) r then
    ((Plane.band (N i) r).card:ℝ)⁻¹ else 0
  have hc : 0 < ((Plane.band (N i) r).card:ℝ) := by
    exact_mod_cast card_pos.mpr (show (Plane.band (N i) r).Nonempty from
      ⟨0,by simp [Plane.band,Plane.rad]⟩)
  funext x
  simp only [loopSum,strip,put_same]
  change ∑ v, F (v-y i) = (1:ℝ)
  rw [show (∑ v, F (v-y i)) = ∑ v, F v from Equiv.sum_comp (Equiv.subRight (y i)) F]
  simp only [F,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,
    mul_inv_cancel₀ hc.ne']

theorem strip_step (y : Point N) (r : ℕ) (x : Point N) (h : i ≠ j) :
    strip y r i (x+Torus.unit N j) = strip y r i x := by
  have he : (x+Torus.unit N j) i = x i := tip_ne x h
  simp only [strip,he]

end

omit [∀ i, NeZero (N i)] in
theorem put_distance (y : Point N) (i : ι) (v : ZMod (N i)) :
    distance y (put y i v) = Plane.rad (v-y i) := by
  rw [distance,sum_eq_single i]
  · rw [put_same]
  · intro j _ h
    simp [put_ne _ _ h,Plane.rad]
  simp

theorem strip_out (h : distance o y + r ≤ s) (hx : s < Plane.rad (x i-o i)) :
    strip y r i x = 0 := by
  have ht : distance o (put y i (x i)) ≤ distance o y + Plane.rad (x i-y i) := by
    rw [← put_distance]
    exact tri ..
  have hu := (mem_filter.mp (axis_band ht i)).2
  rw [put_same] at hu
  unfold strip
  split
  next hh =>
    have := (mem_filter.mp hh).2
    omega
  rfl

end Exciton.Boreas.Vortex
