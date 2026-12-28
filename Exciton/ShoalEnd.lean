module

public import Exciton.ShoalForce
public import Exciton.ShoalChange

/-! Evaluate each local quotient in a coordinate system rooted at its own insertion. -/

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

variable {ξ : ℝ} {i j : Point N} {b₁ b₂ : Bool} {t u : Point N → ℝ}
  {A B : Edge N → ℝ} {C : Point N → Option Letter}

variable {D : Point N → Option Letter} {θ φ : Point N → ℂ} {k : ℕ}

variable (P : Tide h hu hw N)
def tipRatio (ψ z : ℂ) (i : Point N) (C D : Point N → Option Letter) (A : Edge N → ℝ) :=
  P.quotient hN C D ψ z (realLift (rooted i A))

def bothAt (ψ z : ℂ) (i j : Point N) (b₁ b₂ : Bool) (A : Edge N → ℝ) :=
  P.tipRatio hN ψ z i (solo j b₂ false) (twinLetter i j b₁ b₂) A *
  P.tipRatio hN ψ z j (noneAt N) (solo j b₂ false) A

theorem tipRatio_eq (hc : Edit i C D) (ψ z : ℂ) (ha : Wound A t) :
    P.tipRatio hN ψ z i C D A = P.quotient hN C D ψ z (realLift t) := by
  refine ha.root (G:=fun x => P.quotient hN C D ψ z (realLift x)) i ?_ ?_
  · intro x j
    have he : parallel (realLift (x+Pi.single j (2*Real.pi))) (realLift x) := by
      intro o
      by_cases ho : o = j
      · right; simp [ho,realLift]
      left; simp [ho,realLift]
    rw [quotient,quotient,P.curve_repeat hN he,P.curve_repeat hN he]
  intro x a
  rw [quotient,quotient,show realLift (fun o => x o + a) = fun o => realLift x o + a from
    funext fun _ => Complex.ofReal_add ..,P.curve_turn hN _ _ hc.before,P.curve_turn hN _ _ hc.after]

namespace Settings
variable {P : Tide h hu hw N} (q : P.Settings K ε η γ)
include q hN

variable (hc : Edit i C D) (hp : phaseRoom ψ) (hz : ‖z‖ ≤ 2)
include hc hp hz

theorem tipRatio_change (hg : γ ≤ 1/10^94) (A B : Edge N → ℝ) :
    ‖P.tipRatio hN ψ z i C D A - P.tipRatio hN ψ z i C D B‖ ≤
      1/2 * ∑ e, fall i e.1 * |A e - B e| := by
  have he := q.pos
  have hf := rooted_change (f:=fun t => P.quotient hN C D ψ z (realLift t))
    (ε:=640*γ) (by positivity) i (q.quotient_step hN hc hp hz) A B
  have hv : Trails.volume (Axis d) ≤ 343 :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 7) (dim_le d)).trans_eq (by norm_num)
  apply hf.trans
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ =>
    mul_nonneg (fall_nn ..) (abs_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left hv he.le,hg]

theorem tipRatio_close (A : Edge N → ℝ) :
    ‖P.tipRatio hN ψ z i C D A - 1‖ ≤ 4*γ :=
  q.quotient_close hN hc hp hz (θ:=realLift (rooted i A)) (by simp [coverBand,realLift])

theorem tipRatio_norm (A : Edge N → ℝ) :
    ‖P.tipRatio hN ψ z i C D A‖ ≤ 2 :=
  q.quotient_norm hN hc hp hz (θ:=realLift (rooted i A)) (by simp [coverBand,realLift])

end Settings
end Tide
end Atlas
end Exciton
