module

public import Exciton.ThawBranch
public import Exciton.DriftMass
public import Exciton.LustreMeasure

/-! The angular prefactor is identical at every twist, including the energy of the zero angle. -/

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

open Rime
variable {ρ : Axis d → ℝ} {t : Point N → ℝ} {ξ μ : ℝ} {k : ℕ}

theorem ref_shift (P : Tide h hu hw N) (ρ : Axis d → ℝ) (t : Point N → ℝ) :
    (P.retune ρ).cosineField (realLift t) - P.cosineField (realLift t) =
      ((P.energy t - (P.retune ρ).energy t : ℝ) : ℂ) := by
  simp only [retune,cosineField,energy,coupling,plain_cost,landscape]
  rw [← sum_sub_distrib,← sum_sub_distrib,Complex.ofReal_sum]
  refine sum_congr rfl fun o _ => ?_
  rw [← sum_sub_distrib,← sum_sub_distrib,Complex.ofReal_sum]
  refine sum_congr rfl fun q _ => ?_
  simp only [cosineTerm,Tide.copyAngle,registerHome,realLift,Complex.ofReal_sub,
    Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_cos,Complex.ofReal_one,
    Complex.ofReal_ofNat,mul_neg,← sub_eq_add_neg,κ₀]
  ring

theorem mass_retune (P : Tide h hu hw N) (ρ : Axis d → ℝ) :
    (P.retune ρ).constantMass hN = P.constantMass hN := by
  have he : (P.retune ρ).basisValue hN (realLift 0) =
      Complex.exp (Complex.ofReal (P.energy 0-(P.retune ρ).energy 0)) * P.basisValue hN (realLift 0) := by
    rw [← P.ref_shift,Complex.exp_sub]
    simp only [basisValue,Scene.reference,atPoint,retune,normalizer,idealValue,cosineField,κ₀]
    field_simp
  rw [constantMass,constantMass,he,norm_mul,Complex.norm_exp,Complex.ofReal_re,Real.exp_sub]
  field_simp

namespace Settings
variable (q : P.Settings K ε η γ)
include q hN

theorem mass_recorded (hp : phaseRoom ψ)
    (hs : 128*(1+Real.pi*P.W) ≤ γ*Fintype.card (Point N)) (t : Point N → ℝ) :
    P.recorded hN ψ t = Real.exp (-P.energy t) * (P.intensity hN ψ t / area
      (Fintype.card (Point N)) (Real.pi*P.W)) := by
  have he : arcLevel P.W (P.line hN (realLift t) (noneAt N) ψ) =
      Real.log (P.intensity hN ψ t) := by
    change Real.log ‖P.sectorArc hN t ψ (noneAt N)‖ = _
    rw [← q.intensity_eq hN hp hs,Complex.norm_real,Real.norm_of_nonneg (q.intensity_pos hN hp hs t).le]
  rw [recorded,he,Real.exp_add,Real.exp_sub,Real.exp_log (q.intensity_pos hN hp hs t),
    Real.exp_log (area_pos (by positivity) (q.profile_real hN t hp).arc_radius)]

theorem exact_density {n : ℕ} [NeZero n] (hn : Fintype.card (Sites s r N) < n)
    (hs : 128*(1+Real.pi*P.W) ≤ γ*Fintype.card (Point N)) (t : Point N → ℝ) :
    density h hu hw P.ρ P.m P.β P.v P.κ₀ t =
      angularScale P hN n * ∑ j : Fin n, P.recorded hN (mesh n j) t := by
  have ha := area_pos (show 0 < (Fintype.card (Point N):ℝ) by positivity)
    (q.profile_real hN t room_zero).arc_radius
  rw [q.density_branches hN hn]
  simp only [angularScale,q.mass_recorded hN (room_mesh _) hs,← mul_sum,← sum_div]
  field_simp

end Settings
end Tide
end Atlas
end Exciton
