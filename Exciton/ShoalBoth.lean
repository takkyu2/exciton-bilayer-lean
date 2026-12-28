module

public import Exciton.ShoalEnd

/-! Exact reconstruction and summable sensitivity of the joint message. -/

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

omit q hN in
theorem factor_variation {a b c e : ℂ} {u v : ℝ} (hb : ‖b‖ ≤ 2) (hc : ‖c‖ ≤ 2)
    (hu' : ‖a-c‖ ≤ u) (hv : ‖b-e‖ ≤ v) : ‖a*b - c*e‖ ≤ 2*(u+v) := by
  rw [show a*b-c*e = (a-c)*b + c*(b-e) by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul]
  linarith only [mul_le_mul hu' hb (norm_nonneg _) ((norm_nonneg _).trans hu'),
    mul_le_mul hc hv (norm_nonneg _) zero_le_two]

variable {ξ : ℝ} {i j : Point N} {b₁ b₂ : Bool} {t u : Point N → ℝ}
  {A B : Edge N → ℝ} {C : Point N → Option Letter}

variable {D : Point N → Option Letter} {θ φ : Point N → ℂ} {k : ℕ}

variable (hp : phaseRoom ψ) (hz : ‖z‖ ≤ 2) (i j : Point N) (b₁ b₂ : Bool)
include hp hz

theorem bothAt_eq (ha : Wound A t) :
    P.bothAt hN ψ z i j b₁ b₂ A = P.message hN (realLift t) ψ z (twinLetter i j b₁ b₂) := by
  have ht : coverBand (realLift t) := by simp [coverBand,realLift]
  rw [bothAt,P.tipRatio_eq hN (edit_first i j b₁ b₂) ψ z ha,
    P.tipRatio_eq hN (edit_second j b₂) ψ z ha,quotient,quotient,
    div_mul_div_cancel₀ (q.curve_ne hN ht (solo_clear j b₂ false) hp hz)]
  rfl

theorem bothAt_close (A : Edge N → ℝ) :
    ‖P.bothAt hN ψ z i j b₁ b₂ A - 1‖ ≤ 16*γ := by
  have he := factor_variation (q.tipRatio_norm hN (edit_second j b₂) hp hz A)
    (by norm_num : ‖(1:ℂ)‖ ≤ 2)
    (q.tipRatio_close hN (edit_first i j b₁ b₂) hp hz A)
    (q.tipRatio_close hN (edit_second j b₂) hp hz A)
  rw [one_mul] at he
  exact he.trans_eq (by ring)

theorem bothAt_norm (A : Edge N → ℝ) :
    ‖P.bothAt hN ψ z i j b₁ b₂ A‖ ≤ 2 := by
  have he := norm_le_norm_sub_add (P.bothAt hN ψ z i j b₁ b₂ A) 1
  rw [norm_one] at he
  linarith only [he,q.bothAt_close hN hp hz i j b₁ b₂ A,q.upper]

theorem bothAt_change (hg : γ ≤ 1/10^94) (A B : Edge N → ℝ) :
    ‖P.bothAt hN ψ z i j b₁ b₂ A - P.bothAt hN ψ z i j b₁ b₂ B‖ ≤
      ∑ e, haze i j e.1 * |A e-B e| := by
  have h₁ := edit_first i j b₁ b₂
  have h₂ := edit_second j b₂
  refine (factor_variation (q.tipRatio_norm hN h₂ hp hz A) (q.tipRatio_norm hN h₁ hp hz B)
    (q.tipRatio_change hN h₁ hp hz hg A B) (q.tipRatio_change hN h₂ hp hz hg A B)).trans_eq ?_
  simp only [haze,add_mul,sum_add_distrib]
  ring

end Settings
end Tide
end Atlas
end Exciton
