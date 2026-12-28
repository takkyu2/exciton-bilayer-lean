module

public import Exciton.ThawFrame

/-! Compare the actual charge integral with the bond minimum at zero twist and at unit torque. -/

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

open Rime
variable {ρ : Axis d → ℝ} {t : Point N → ℝ} {ξ μ : ℝ} {k : ℕ}

def scanned (q : P.Settings K ε η γ) (hN : ∀ i, 3 ≤ N i) {ψ : ℂ} (hp : phaseRoom ψ)
    (t : Point N → ℝ) (ρ : Axis d → ℝ) (μ : ℝ) :=
  (q.basin hN hp).low (angleBond (side s r) (μ • ρ) t)

theorem scanned_near (hr : P.ρ = 0) (hp : phaseRoom ψ) (hx : SampleStep N γ P.W ξ)
    (t : Point N → ℝ) (ρ : Axis d → ℝ) (μ : ℝ)
    (hf : Shape (P.family hN ψ t ρ μ) (Fintype.card (Point N)) γ P.W) :
    |q.scanned hN hp t ρ μ-hf.bottom| ≤ 1/10^20 := by
  let A := angleBond (side s r) (μ • ρ) t
  let G := P.reduced hN (noneAt N) ψ
  let b := q.basin hN hp
  obtain ⟨k,hn,hv⟩ := hx.remote
  have hc (x : ℝ) (hx' : |x| ≤ 1/4) :
      |height (P.family hN ψ t ρ μ) x - spread G x A| ≤ 1/10^20 :=
    (q.family_near hN hr hp (z:=x)
      (by rw [Complex.norm_real,Real.norm_eq_abs]; linarith) hn ρ t μ).trans
      (hv.trans (by nlinarith [hx.tight.unit,hx.tight.pos]))
  have hl := b.below A hf.central
  have hh := hf.rise (b.small A)
  have hs : 0 ≤ (Fintype.card (Point N):ℝ)*(b.site A-hf.center)^2/8 := by positivity
  change |b.low A-height (P.family hN ψ t ρ μ) hf.center| ≤ _
  have he : b.low A = spread G (b.site A) A := rfl
  change b.low A ≤ spread G hf.center A at hl
  rw [abs_le]
  constructor <;> linarith only [he,hl,hh,hs,abs_le.mp (hc _ hf.central),abs_le.mp (hc _ (b.small A))]

theorem reading (hr : P.ρ = 0) (hp : phaseRoom ψ) (hg : γ ≤ 1/10^94)
    (D : CoolingData P.coupling) (ht : torque N (side s r) P.coupling ρ = (1/4:ℝ)^2)
    (hx : SampleStep N γ P.W ξ) (t : Point N → ℝ) :
    Glide.Reading (arcFee (Fintype.card (Point N)) P.W (P.family hN ψ t ρ))
      (q.scanned hN hp t ρ) ξ :=
  (q.family_course hN hr hp hg D ht hx t).reading (fun μ => q.scanned_near hN hr hp hx t ρ μ _)

end Settings
end Tide
end Atlas
end Exciton
