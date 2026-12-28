module

public import Exciton.ThawRate

/-! Comparison with exactly the same zero-twist extension for the whole real line of twists. -/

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

def family (P : Tide h hu hw N) (hN : ∀ i, 3 ≤ N i) (ψ : ℂ) (t : Point N → ℝ)
    (ρ : Axis d → ℝ) (μ : ℝ) :=
  (P.retune (μ • ρ)).line hN (realLift t) (noneAt N) ψ

structure SampleStep (N : Axis d → ℕ) [∀ i, NeZero (N i)] (γ R ξ : ℝ) : Prop where
  tight : Glide.Tight (Fintype.card (Point N)) γ R ξ
  divider : ∃ n : ℕ, (n:ℝ)*ξ = 1
  remote : ∃ k : ℕ, (∀ b, 6*k+13 ≤ N b) ∧ 8*(Fintype.card (Point N):ℝ)^2*fade k ≤ ξ^2/10^25

namespace Settings
variable (q : P.Settings K ε η γ)
include q hN

theorem family_near (hr : P.ρ = 0) (hp : phaseRoom ψ) (hz : ‖z‖ ≤ 2)
    (hn : ∀ b, 6*k+13 ≤ N b) (ρ : Axis d → ℝ) (t : Point N → ℝ) (μ : ℝ) :
    |height (P.family hN ψ t ρ μ) z -
      remake (P.reduced hN (noneAt N) ψ z) (angleBond (side s r) (μ • ρ) t)| ≤
        8*(Fintype.card (Point N):ℝ)^2*fade k := by
  have hh : (P.retune (μ • ρ)).retune 0 = P := by
    unfold retune
    simp only [← hr]
  have ha := (q.retuned (μ • ρ)).comparison hN hp hz hn t
  unfold logError at ha
  rw [hh] at ha
  rw [family,(q.retuned _).height_eq hN]
  exact ha

theorem family_soft (hr : P.ρ = 0) (hp : phaseRoom ψ) (hg : γ ≤ 1/10^94)
    (D : CoolingData P.coupling) (ht : torque N (side s r) P.coupling ρ = (1/4:ℝ)^2)
    (hn : ∀ b, 6*k+13 ≤ N b) (hv : 8*(Fintype.card (Point N):ℝ)^2*fade k ≤ ξ^2/10^25)
    (t : Point N → ℝ) : Gentle (P.family hN ψ t ρ) ξ := by
  intro z hz μ
  have ha (u : ℝ) := (q.family_near hN hr hp hz hn ρ t u).trans hv
  have hh := D.edge_bend (dim_le d) ht q.pos hg (q.coated hN hp hz).extension.regular t μ ξ
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (ha (μ+ξ)),abs_le.mp (ha (μ-ξ)),abs_le.mp (ha μ),
    abs_le.mp hh,sq_nonneg ξ]

theorem family_course (hr : P.ρ = 0) (hp : phaseRoom ψ) (hg : γ ≤ 1/10^94)
    (D : CoolingData P.coupling) (ht : torque N (side s r) P.coupling ρ = (1/4:ℝ)^2)
    (hx : SampleStep N γ P.W ξ) (t : Point N → ℝ) :
    Course (P.family hN ψ t ρ) (Fintype.card (Point N)) γ P.W ξ := by
  obtain ⟨k,hn,hv⟩ := hx.remote
  exact ⟨fun u => (q.retuned (u • ρ)).profile_real hN t hp,
    fun u => (q.retuned (u • ρ)).profile_pos hN t hp,by linarith,hx.tight,
    q.family_soft hN hr hp hg D ht hn hv t,
    q.family_soft hN hr hp hg D ht hn
      (hv.trans (by nlinarith [hx.tight.unit,hx.tight.pos] : ξ^2/10^25 ≤ 1^2/10^25)) t,
    hx.divider⟩

end Settings
end Tide
end Atlas
end Exciton
