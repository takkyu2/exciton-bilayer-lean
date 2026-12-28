module

public import Exciton.ShoalEdit

/-! An exponentially localized response to changing a single site angle. -/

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

variable (hc : Edit i C D) (hp : phaseRoom ψ) (hz : ‖z‖ ≤ 2)
include hc hp hz

theorem quotient_site (ht : coverBand θ) (hv : coverBand φ)
    (ha : ∀ o, o ≠ j → θ o = φ o) :
    ‖P.quotient hN C D ψ z θ - P.quotient hN C D ψ z φ‖ ≤
      320*γ*(1/2:ℝ)^distance i j := by
  by_cases hd : 2 ≤ distance i j
  · let k := distance i j - 2
    have hk : distance i j = k+2 := by unfold k; omega
    refine (q.quotient_local hN hc hp hz ht hv (k:=k) fun o ho => ha o
      (by rintro rfl; omega)).trans ?_
    rw [hk,pow_add,fade]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/16)
      (by norm_num : (1:ℝ)/16 ≤ 1/2) k) q.pos.le]
  have hb := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (by omega : distance i j ≤ 1)
  refine (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans ?_
  rw [norm_sub_rev 1]
  linarith only [q.quotient_close hN hc hp hz ht,q.quotient_close hN hc hp hz hv,
    mul_le_mul_of_nonneg_left hb q.pos.le,q.pos]

theorem quotient_step (t : Point N → ℝ) (j : Point N) (v : ℝ) (hv : |v| < 1/2) :
    ‖P.quotient hN C D ψ z (realLift (t+Pi.single j v)) -
      P.quotient hN C D ψ z (realLift t)‖ ≤ 640*γ*(1/2:ℝ)^distance i j * |v| := by
  let f := fun a : ℂ => motion (realLift t) j j a 0
  have hf (o : Point N) : Differentiable ℂ (f · o) := by
    unfold f motion
    split <;> fun_prop
  have hu₀ (a : ℂ) (ha : a ∈ Knots.inner) : coverBand (f a) :=
    motion_strip (by simp [realLift]) j j ha Knots.origin
  let g := fun a => P.quotient hN C D ψ z (f a)
  have hd : DifferentiableOn ℂ g Knots.inner := (q.quotient_live hN hc hp hz).line f _ hf hu₀
  have he (a : ℝ) : g a = P.quotient hN C D ψ z (realLift (t+Pi.single j a)) := by
    have h₁ := motion_real t j j a 0
    rw [Complex.ofReal_zero,Pi.single_zero,add_zero] at h₁
    exact congrArg (P.quotient hN C D ψ z) h₁
  have h₀ : g 0 = P.quotient hN C D ψ z (realLift t) := by simpa using he 0
  have hh : Set.MapsTo g (Metric.ball 0 (1/2))
      (Metric.closedBall (g 0) (320*γ*(1/2:ℝ)^distance i j)) := by
    intro a ha
    rw [Metric.mem_closedBall,dist_eq_norm,h₀]
    exact q.quotient_site (φ:=realLift t) hN hc hp hz (hu₀ a ha) (by simp [coverBand,realLift])
      fun o ho => by simp [f,motion,ho]
  have hh' := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hh
    (show (v:ℂ) ∈ Knots.inner from in_inner.mpr (by simpa using hv))
  rw [he,h₀,dist_eq_norm,dist_zero_right,Complex.norm_real,Real.norm_eq_abs] at hh'
  exact hh'.trans_eq (by ring)

end Settings
end Tide
end Atlas
end Exciton
