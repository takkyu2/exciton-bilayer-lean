module

public import Exciton.GlideLog

/-! Borel-Carathéodory and two divided differences give explicit second-order control on the inner disk. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Glide

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

theorem difference_bound (hM : 0 < M) (hd : DifferentiableOn ℂ f (ball 0 (3/2)))
    (h₀ : f 0 = 0) (ht : ∀ z ∈ ball (0:ℂ) (3/2), (f z).re ≤ M) :
    ∀ z, ‖z‖ ≤ 1 → ‖f z - z*deriv f 0‖ ≤ 16*M*‖z‖^2 := by
  have hi : ball (0:ℂ) (5/4) ⊆ ball 0 (3/2) := ball_subset_ball (by norm_num)
  have h₁ : MapsTo f (ball (0:ℂ) (5/4)) (closedBall (f 0) (10*M)) := by
    intro z hz
    have hh := Complex.borelCaratheodory_zero hM hd ht (by norm_num) (hi hz) h₀
    rw [mem_ball_zero_iff] at hz
    rw [h₀,mem_closedBall_zero_iff]
    refine hh.trans ((div_le_iff₀ (by linarith)).mpr ?_)
    nlinarith
  have hs (z : ℂ) (hz : z ∈ ball (0:ℂ) (5/4)) : ‖dslope f 0 z‖ ≤ 8*M := by
    have hh := Complex.norm_dslope_le_div_of_mapsTo_ball (hd.mono hi) h₁ hz
    linarith
  have h₂ : MapsTo (dslope f 0) (ball 0 (5/4)) (closedBall (dslope f 0 0) (16*M)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le ..).trans (by linarith [hs _ hz,hs 0 (mem_ball_self (by norm_num))])
  have hd' : DifferentiableOn ℂ (dslope f 0) (ball 0 (5/4)) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ (by norm_num : (0:ℝ) < 5/4))).mpr (hd.mono hi)
  intro z hz
  have hp : z ∈ ball (0:ℂ) (5/4) := mem_ball_zero_iff.mpr (by linarith)
  have hl := Complex.norm_dslope_le_div_of_mapsTo_ball hd' h₂ hp
  have hx : f z - z*deriv f 0 = z^2 * dslope (dslope f 0) 0 z := by
    have ha := sub_smul_dslope f 0 z
    have hb := sub_smul_dslope (dslope f 0) 0 z
    simp only [sub_zero,smul_eq_mul,dslope_same,h₀] at ha hb
    rw [sq,mul_assoc,hb,mul_sub,ha]
  rw [hx,norm_mul,norm_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

end Glide

end Exciton
