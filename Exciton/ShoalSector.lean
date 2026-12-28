module

public import Exciton.ShoalTrace

/-! The exact fixed-charge arc and its ratio vary continuously in every site angle. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

open Grove Grove.Fan Torus Magnet Cold Embed Spread Fermi Virtual Coupled Desk
open Layout Thermal Ribbon Expansion Partitioned Clockwork Filter Topology
open scoped Kronecker ComplexConjugate ComplexOrder
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {N : Axis d → ℕ} [∀ i, NeZero (N i)]
    {U w : ℝ} {h : Wide s r} {hu : 0 < U} {hw : 0 < w}

namespace Tide
open Glide Reservoir Knots Boreas.Vortex Torus.Trails
variable (hN : ∀ i, 3 ≤ N i) {P : Tide h hu hw N} {K ε η γ : ℝ} {ψ z : ℂ}

namespace Settings
variable (q : P.Settings K ε η γ)
include q hN

variable {ξ : ℝ} {i j : Point N} {b₁ b₂ : Bool} {t u : Point N → ℝ}
  {A B : Edge N → ℝ} {C : Point N → Option Letter}

variable {D : Point N → Option Letter} {θ φ : Point N → ℂ} {k : ℕ}

theorem sector_cont (ψ : ℂ) (hc : clear C) :
    Continuous fun t => P.sectorArc hN t ψ C := by
  have hd : Continuous fun t => P.symbol (realLift t) C * P.radius hN (realLift t) :=
    ((P.continuous_symbol C).comp continuous_realLift).mul
      (Complex.continuous_ofReal.comp ((P.continuous_basis hN).comp continuous_realLift).norm)
  have hn (t : Point N → ℝ) : P.symbol (realLift t) C * P.radius hN (realLift t) ≠ 0 :=
    mul_ne_zero (label_ne hu hw C (copyAngle s r (realLift t))
      (by simp [copyAngle,realLift]) hc P.a P.F)
      (q.positive hN (θ₀:=realLift t) (by simp [realLift])).ne'
  unfold sectorArc line profile
  simp_rw [arc_price]
  exact ((P.continuous_read_arc C ψ).comp continuous_realLift).div hd hn

theorem intensity_cont (ψ : ℂ) : Continuous (P.intensity hN ψ) :=
  Complex.continuous_re.comp (q.sector_cont hN ψ none_clear)

theorem trial_cont (hp : phaseRoom ψ) (hx : |ξ| ≤ 1/4) :
    Continuous (P.branchShare hN ψ ξ) := by
  have hr : Continuous (fun t => P.reduced hN (noneAt N) ψ ξ t) := by
    rw [continuous_iff_continuousAt]
    intro t
    rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
    have hh : Continuous (fun u : Point N → ℝ => 10^20*γ*∑ e, |Trails.slope u e - Trails.slope t e|) := by
      unfold Trails.slope; fun_prop
    have ht := hh.tendsto t
    simp only [sub_self,abs_zero,sum_const_zero,mul_zero] at ht
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (Eventually.of_forall fun u => ?_) ht
    rw [Real.dist_eq]
    have he := q.pos
    have hz : ‖(ξ:ℂ)‖ ≤ 2 := by rw [Complex.norm_real,Real.norm_eq_abs]; linarith
    refine (wound_change (by positivity) (q.decomposition hN none_clear hp hz)
      (.slope_self u) (.slope_self t)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hv : Trails.volume (Axis d) ≤ 343 :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 7) (dim_le d)).trans_eq (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (volume_nn _) hv 3) he.le,he]
  exact (q.intensity_cont hN ψ).div (continuous_const.mul hr.rexp)
    fun t => mul_ne_zero (q.areaScale_pos hN hp).ne' (Real.exp_pos _).ne'


variable (hp : phaseRoom ψ) (hs : 128*(1+Real.pi*P.W) ≤ γ*sizeR N)
include hp hs

theorem indicated_cont (hc : clear C) :
    Continuous fun t => P.indicated hN t ψ C :=
  (q.sector_cont hN ψ hc).div (q.sector_cont hN ψ none_clear)
    (fun t => (q.arc_weight hN hp t hs).ne')

end Settings
end Tide
end Atlas
end Exciton
