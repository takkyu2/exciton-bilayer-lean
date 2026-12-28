module

public import Exciton.MeltBounds
public import Exciton.MeltChoice

/-! A stiffness bound independent of the number of cells, at the physical phase per lattice step. -/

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

theorem large_stiffness (hr : P.ρ = 0) (hg : γ ≤ 1/10^94)
    (D : CoolingData P.coupling) (hb : Boreas.Vortex.broad N) (hw' : Boreas.Vortex.regular N)
    (fit : FitsBox N C) (hc : (Fintype.card (Point (side (d:=d) s r)):ℝ) ≤ C)
    (hK : ∑ i, P.coupling i ≤ C) (hc' : 1+36*P.β*w ≤ C)
    (hm : P.m ≤ Fintype.card (Sites s r N)) (hβ : 0 < P.β)
    (hw₀ : ∀ e, |specimen h w P.v N e| ≤ w)
    (hs : 128*(1+Real.pi*P.W) ≤ γ*Fintype.card (Point N)) (ρ : Axis d → ℝ) :
    1/(4000*P.β*Fintype.card (Point (side (d:=d) s r))) * (∑ i, (ρ i)^2) ≤
      stiffness (specimen h w P.v N) P.m U P.β ρ (-ρ) := by
  have hx := fit.sample (by linarith : γ ≤ 1) ((q.profile_real hN 0 room_zero).arc_radius) hs
  have hc₀ := hc.trans fit.2.1
  have hV := sites_upper (N:=N) (P:=side s r) (by exact_mod_cast hc₀)
  have ht := has_step fit.1.1 (by positivity) hV
  have he := graph_extent (specimen h w P.v N) (dim_le d) hw.le hV
    (by rw [abs_of_pos hβ]; exact hc'.trans fit.2.1)
  exact q.all_twists hN hr hg D hb hw' hx ht.small
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hK.trans fit.2.1) (Nat.cast_nonneg _))
      ht.pos.le).trans ht.spin) hm hβ hw₀ he ht.inside ht.price ρ

end Settings
end Tide
end Atlas
end Exciton
