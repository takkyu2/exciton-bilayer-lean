module

public import Exciton.ReefArc
public import Exciton.SpireMass

/-! Normalize a reflected arc by a trial height, including the minimizing height. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate ComplexOrder
namespace Exciton.Glide
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

open Real

def share (f : ℂ → ℂ) (M R a : ℝ) := ‖arc f (π*R) 0‖ / (area M (π*R)*exp a)

theorem share_nonneg (hf : Shape f M δ R) (a : ℝ) : 0 ≤ share f M R a := by
  have ha := area_pos hf.positive hf.arc_radius
  unfold share
  positivity

theorem share_shift (f : ℂ → ℂ) (M R a b : ℝ) :
    share f M R a = share f M R b * exp (b-a) := by
  rw [share,share,exp_sub]
  have ht : exp b ≠ 0 := (exp_pos _).ne'
  rw [div_mul_div_comm,mul_right_comm (area ..) (exp b), mul_div_mul_right _ _ ht]

theorem share_scale (hf : Shape f M δ R) (hx : |x| ≤ 1/4) :
    share f M R (height f x) = ‖arc f (π*R) 0/f x‖/area M (π*R) := by
  rw [share,height,exp_log (norm_pos_iff.mpr (hf.real_ne hx)),norm_div,div_div,
    mul_comm (area ..)]

theorem share_compare (hf : Shape f M δ R) (hg : Shape g M δ R)
    (hr : Reflected f) (hs : Reflected g) (hx : |x| ≤ 1/4) (hc : 0 < c)
    (hv : ∀ z : ℂ, ‖z‖ ≤ 2 → |height g z - height f z| ≤ c)
    (hn : 128*(1+π*R) ≤ δ*M) :
    |share g M R (height g x) - share f M R (height f x)| ≤
      (512*c+128*δ)/√M := by
  have ha := area_pos hf.positive hf.arc_radius
  rw [share_scale hf hx,share_scale hg hx,← sub_div,abs_div,abs_of_pos ha,div_le_iff₀ ha]
  exact (abs_norm_sub_norm_le ..).trans (compare_arcs hf hg hr hs hx hc hv hn)

theorem Shape.share_bottom (hf : Shape f M δ R) (h₀ : 0 < f 0)
    (hn : 128*(1+π*R) ≤ δ*M) :
    |share f M R hf.bottom - 1| ≤ 2053*δ := by
  have ha := mul_pos (area_pos hf.positive hf.arc_radius) (exp_pos hf.bottom)
  rw [share,div_sub_one ha.ne',abs_div,abs_of_pos ha,div_le_iff₀ ha]
  have he := (abs_norm_sub_norm_le ..).trans (hf.arc_bottom h₀ hn hf.self hf.smooth)
  rwa [Complex.norm_real,Real.norm_of_nonneg ha.le] at he

end Exciton.Glide
