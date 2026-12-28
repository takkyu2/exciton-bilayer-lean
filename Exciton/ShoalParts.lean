module

public import Exciton.ShoalBoth

/-! Real and imaginary edge sensitivities of the transmitted insertion. -/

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

variable (hp : phaseRoom ψ) (hz : ‖z‖ ≤ 2) (i j : Point N) (b₁ b₂ : Bool)
include hp hz

theorem bothAt_real (hg : γ ≤ 1/10^94) :
    SlopeControl (haze i j) fun A => (P.bothAt hN ψ z i j b₁ b₂ A).re := by
  intro A B
  rw [← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (q.bothAt_change hN hp hz i j b₁ b₂ hg A B)

theorem bothAt_imag (hg : γ ≤ 1/10^94) :
    SlopeControl (haze i j) fun A => (P.bothAt hN ψ z i j b₁ b₂ A).im := by
  intro A B
  rw [← Complex.sub_im]
  exact (Complex.abs_im_le_norm _).trans (q.bothAt_change hN hp hz i j b₁ b₂ hg A B)

theorem bothAt_cont (hg : γ ≤ 1/10^94) : Continuous (P.bothAt hN ψ z i j b₁ b₂) := by
  have hr := (q.bothAt_real hN hp hz i j b₁ b₂ hg).continuous
  have hi := (q.bothAt_imag hN hp hz i j b₁ b₂ hg).continuous
  exact ((Complex.continuous_ofReal.comp hr).add
    ((Complex.continuous_ofReal.comp hi).mul_const Complex.I)).congr (fun A => Complex.re_add_im _)

end Settings
end Tide
end Atlas
end Exciton
