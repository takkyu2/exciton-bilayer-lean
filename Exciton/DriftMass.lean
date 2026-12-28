module

public import Exciton.DriftTranslate
public import Exciton.FloeMicro

/-! Retain the exact layer normalization in the two-number projection. -/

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

def angularScale (P : Tide h hu hw N) (hN : ∀ i, 3 ≤ N i) (n : ℕ) :=
  area (Fintype.card (Point N)) (Real.pi*P.W) * P.constantMass hN /
    ((n:ℝ)*breadth P.W*Real.exp (P.β*(building h hu hw N).offset))

theorem angular_pos (n : ℕ) [NeZero n] : 0 < angularScale P hN n := by
  have ha := area_pos (show 0 < (Fintype.card (Point N):ℝ) by positivity)
    (q.profile_real hN 0 room_zero).arc_radius
  have hb : 0 < breadth P.W := breadth_positive q.span
  have hc := q.mass_pos hN
  exact div_pos (mul_pos ha hc) (mul_pos (mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) hb) (Real.exp_pos _))

def weightAt (q : P.Settings K ε η γ) (hN : ∀ i, 3 ≤ N i)
    {ψ : ℂ} (hp : phaseRoom ψ) (t : Point N → ℝ) :=
  Real.exp (-P.energy t + (q.profile_real hN t hp).bottom)

theorem angular_sum {n : ℕ} [NeZero n] (hn : Fintype.card (Sites s r N) < n)
    (hs : 128*(1+Real.pi*P.W) ≤ γ*Fintype.card (Point N)) (t : Point N → ℝ) :
    let z := angularScale P hN n * ∑ j : Fin n, q.weightAt hN (room_mesh j) t
    |density h hu hw P.ρ P.m P.β P.v P.κ₀ t - z| ≤ 2053*γ*z := by
  let A := area (Fintype.card (Point N)) (Real.pi*P.W)
  have ha : 0 < A := area_pos (by positivity) (q.profile_real hN 0 room_zero).arc_radius
  have hb : 0 < breadth P.W := breadth_positive q.span
  have hc := q.mass_pos hN
  let d₀ := Real.exp (P.β*(building h hu hw N).offset)
  have hd : 0 < d₀ := Real.exp_pos _
  let α := (n:ℝ)*breadth P.W
  have hl : 0 < α := mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) hb
  have hv : 0 < ‖P.basisValue hN (realLift t)‖ :=
    norm_pos_iff.mpr (q.basic hN (by simp [realLift]))
  have hh := mass_error hl ha hd hv hc (P.scale_mass hN t) (q.sum_plain hN hn hs t)
  simp only [weightAt,Real.exp_add,← mul_sum,← mul_assoc] at hh ⊢
  exact hh

end Settings
end Tide
end Atlas
end Exciton
