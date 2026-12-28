module

public import Exciton.ThawPhysical

/-! A pointwise inequality between exact projected weights and three compact-angle weights. -/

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

def recorded (P : Tide h hu hw N) (hN : ∀ i, 3 ≤ N i) (ψ : ℂ) (t : Point N → ℝ) :=
  Real.exp (-P.energy t + (arcLevel P.W (P.line hN (realLift t) (noneAt N) ψ) -
    Real.log (area (Fintype.card (Point N)) (Real.pi*P.W))))

def chartWeight (P : Axis d → ℕ) (K ρ : Axis d → ℝ) (B : (Edge N → ℝ) → ℝ)
    (t : Point N → ℝ) := Real.exp (-spinCost P K ρ t + B (angleBond P ρ t))

theorem retune_same (hr : P.ρ = 0) : P.retune 0 = P := by
  unfold retune; simp only [← hr]

namespace Settings
variable (q : P.Settings K ε η γ)
include q hN

theorem read_compare (hr : P.ρ = 0) (hp : phaseRoom ψ) (hg : γ ≤ 1/10^94)
    (D : CoolingData P.coupling) (ht : torque N (side s r) P.coupling ρ = (1/4:ℝ)^2)
    (hx : SampleStep N γ P.W ξ) (hu' : ξ ≤ 1/1000)
    (hs : ξ*(Fintype.card (Point N)*∑ i, P.coupling i) ≤ 1/10^5) (t : Point N → ℝ) :
    let F := fun σ => (P.retune σ).recorded hN ψ t
    let G := fun σ => chartWeight (side s r) P.coupling σ (q.basin hN hp).low t
    F (ξ • ρ)+F (-(ξ • ρ))-(2-ξ^2/1000)*F 0 ≤
      1.051*ξ^2*(G ρ+G (-ρ)-(2-1/130)*G 0) := by
  obtain ⟨L,C,hc⟩ := D.spin_step ht hx.tight.pos hs t
  have hh := (q.reading hN hr hp hg D ht hx t).compare hc hx.tight.pos hu'
  simp only [spinLog,Glide.arcFee,Tide.family,scanned,zero_smul,one_smul,neg_smul] at hh
  simp only [recorded,energy,chartWeight]
  exact hh

end Settings
end Tide
end Atlas
end Exciton
