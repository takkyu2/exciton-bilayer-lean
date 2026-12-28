module

public import Exciton.MeltAll
public import Exciton.ThawDrop
public import Exciton.ChorusWord

/-! From the unmarked two-number trace to the physical counterflow stiffness of the microscopic hopping pattern. -/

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

variable {C M V R : ℝ}

open Weak

theorem all_twists (hr : P.ρ = 0) (hg : γ ≤ 1/10^94)
    (D : CoolingData P.coupling) (hb : Boreas.Vortex.broad N) (hw' : Boreas.Vortex.regular N)
    (hx : SampleStep N γ P.W ξ) (hu' : ξ ≤ 1/1000)
    (hs : ξ*(Fintype.card (Point N)*∑ i, P.coupling i) ≤ 1/10^5)
    (hm : P.m ≤ Fintype.card (Sites s r N)) (hβ : 0 < P.β)
    (hc : ∀ e, |specimen h w P.v N e| ≤ w)
    (he : extensive (grid (specimen h w P.v N)) P.β w ≤ C)
    (hv : ξ*Fintype.card (Sites s r N) < 1/C)
    (h₁ : 12*C^3*(ξ*Fintype.card (Sites s r N)) ≤ 1/(4000*(Fintype.card (Sites s r N):ℝ)^2))
    (ρ : Axis d → ℝ) :
    1/(4000*P.β*Fintype.card (Point (side (d:=d) s r))) * (∑ i, (ρ i)^2) ≤
      stiffness (specimen h w P.v N) P.m U P.β ρ (-ρ) := by
  apply all_directions hm D hβ
  intro σ ht
  exact seam_control (fun i => (hN i).trans (Nat.le_mul_of_pos_left _ (NeZero.pos (side s r i))))
    hm U hβ hw.le hc (within_unit D ht) he hx.tight.pos hv h₁
    (q.micro_drop hN hr hg D hb hw' ht hx hu' hs)

end Settings
end Tide
end Atlas
end Exciton
