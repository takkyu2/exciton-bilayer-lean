module

public import Exciton.JettyAverage
public import Exciton.HarborExact
public import Exciton.DriftAll
public import Exciton.FloeMicro

/-! Exact number projection of a marked expectation, with the area factor common to all phases. -/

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

omit q hN in
theorem real_mix {I : Type} [Fintype I] [Nonempty I] {B : I → ℝ}
    (hB : ∀ i, 0 < B i) (z : ℂ) (T : I → ℂ) :
    (∑ i, B i) * (z * ((∑ i, (B i:ℂ) * T i) / ∑ i, (B i:ℂ))).re =
      ∑ i, B i * (z*T i).re := by
  have hp := sum_pos (s:=univ) (fun i _ => hB i) univ_nonempty
  rw [← Complex.ofReal_sum,← mul_div_assoc,Complex.div_ofReal_re,mul_div_cancel₀ _ hp.ne',
    mul_sum,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm,Complex.re_ofReal_mul]

def pairWeight (hp : phaseRoom ψ) (i j : Point N) (b₁ b₂ : Bool) (t : Point N → ℝ) :=
  pairMode i j (q.chargedAt hN hp i j b₁ b₂) t * q.weightAt hN hp t

theorem pair_scale (hp : phaseRoom ψ) (i j : Point N) (b₁ b₂ : Bool) (t : Point N → ℝ) :
    P.areaScale * q.pairWeight hN hp i j b₁ b₂ t =
      Real.exp (-P.energy t) * (P.intensity hN ψ t *
        (harmonic i j (realLift t) * P.indicated hN t ψ (twinLetter i j b₁ b₂)).re) := by
  rw [pairWeight,pairMode,chargedAt,weightAt,q.minimum_slope hN hp,Complex.ofReal_sub,
    ← mul_assoc (Complex.exp _),mul_comm _ (↑(P.ratioAt _ _ _ _):ℂ),Complex.re_ofReal_mul,
    Real.exp_add]
  have he := ratioAt_scale hN P ψ t (q.profile_real hN t hp).bottom
  have he' := (eq_div_iff (q.areaScale_pos hN hp).ne').mp he
  rw [← he',harmonic]
  unfold realLift
  ring

end Settings
end Tide
end Atlas
end Exciton
