module

public import Exciton.FloeLayers

/-! Summable mixed bounds for all restoration layers with site-dependent sources. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Real Glaze Knots Torus.Trails
variable {G : ℂ → (Point N → ℝ) → ℝ} {c ξ η u v : ℝ} {i₀ j₀ : Point N} {k : ℕ}
    {e f : Edge N} {A : Edge N → ℝ} {Q : ι → Arc} {p : Wind N}

def whisper := (1:ℝ)/10^60

theorem whisper_pos : 0 < whisper := by unfold whisper; positivity

namespace Layers
variable (h : Layers G c)
include h

theorem volume_le : Trails.volume ι ≤ 343 := by
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 7) h.dim).trans_eq (by norm_num)

theorem toll_le (e f : Edge N) : Trails.toll (128*c) e f ≤ rawMatrix N ι whisper e f := by
  have hc := h.pos
  have hv := pow_le_pow_left₀ (volume_nn ι) h.volume_le 3
  unfold Trails.toll rawMatrix
  apply mul_le_mul_of_nonneg_right _ (fall_nn ..)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.small
    (by norm_num : (0:ℝ) ≤ 128)) (by norm_num : (0:ℝ) ≤ 16)) hv
    (by have := volume_nn ι; positivity) (by positivity)).trans (by norm_num [whisper])

theorem one_center (i : Point N) (A : Edge N → ℝ) (x u v : ℝ) :
    |Saddle.rectangle (layerSum G i A) x u v| ≤ whisper * |u| * |v| := by
  have hc := h.pos
  have he (k : ℕ) := (h.bend i k A).mixed (by positivity) x u v
  have hh : (∑ k ∈ range (last N+1), 2*(40000*(c*(1/16:ℝ)^k))) ≤ whisper := by
    simp only [← mul_sum]
    have ha := (sum_le_sum (s:=range (last N+1)) fun k _ =>
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num : (1/16:ℝ) ≤ 1/2) k).trans
      (half_le _)
    linarith only [mul_le_mul_of_nonneg_left ha hc.le,h.small,
      show whisper = (1:ℝ)/10^60 from rfl]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (abs_nonneg u)) (abs_nonneg v))
  simp only [Saddle.rectangle,layerSum,← sum_sub_distrib,sum_mul]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k _ => he k)

theorem meet (i : Point N) (e : Edge N) (A : Edge N → ℝ) (x u v : ℝ) :
    |layerSum G i (A+Pi.single e u) (x+v) - layerSum G i (A+Pi.single e u) x -
      (layerSum G i A (x+v) - layerSum G i A x)| ≤ whisper * fall e.1 i * |u| * |v| := by
  have hc := h.pos
  have hv := volume_nn ι
  have hh : (∑ k ∈ range (last N+1), fee c i k e) * 17 ≤ whisper * fall e.1 i := by
    unfold Trails.fee
    rw [← mul_sum,mul_right_comm _ (fall _ _),mul_right_comm _ (fall _ _)]
    apply mul_le_mul_of_nonneg_right _ (fall_nn ..)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left h.small (by norm_num : (0:ℝ) ≤ 8320))
      h.volume_le hv (by positivity)) (half_le _) (by positivity) (by positivity))
      (by norm_num : (0:ℝ) ≤ 17)).trans ?_
    norm_num [whisper]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (abs_nonneg u)) (abs_nonneg v))
  simp only [layerSum,← sum_sub_distrib,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun k _ => ?_)
  exact (h.mixed A i k e x u v).trans_eq (by ring)

end Layers

end Exciton.Boreas.Vortex
