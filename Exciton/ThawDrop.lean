module

public import Exciton.ThawGridMass
public import Exciton.ThawGrid

/-! A negative symmetric difference for the microscopic fixed-number partition function in both dimensions. -/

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

open Boreas.Vortex.Drift

theorem micro_drop (hr : P.ρ = 0) (hg : γ ≤ 1/10^94)
    (D : CoolingData P.coupling) (hb : Boreas.Vortex.broad N) (hw' : Boreas.Vortex.regular N)
    (ht : torque N (side s r) P.coupling ρ = (1/4:ℝ)^2)
    (hx : SampleStep N γ P.W ξ) (hu' : ξ ≤ 1/1000)
    (hs : ξ*(Fintype.card (Point N)*∑ i, P.coupling i) ≤ 1/10^5) :
    let Z₀ := microscopic h w N P.m P.v P.β U
    Z₀ (ξ • ρ)+Z₀ (-(ξ • ρ)) ≤ (2-ξ^2/1000)*Z₀ 0 := by
  let n := Fintype.card (Sites s r N)+1
  let : NeZero n := ⟨Nat.succ_ne_zero _⟩
  have hn : Fintype.card (Sites s r N) < n := Nat.lt_succ_self _
  let Z₀ := microscopic h w N P.m P.v P.β U
  let C := angularScale P hN n
  let L (j : Fin n) := (q.basin hN (room_mesh j)).low
  let F (σ : Axis d → ℝ) (j : Fin n) := (P.retune σ).recorded hN (mesh n j)
  let G (σ : Axis d → ℝ) (j : Fin n) := chartWeight (side s r) P.coupling σ (L j)
  let V (σ : Axis d → ℝ) (j : Fin n) := compactZ (side s r) P.coupling σ (-(L j))
  have h₁ (σ : Axis d → ℝ) (j : Fin n) :
      Tendsto (fun m => gridAvg m (G σ j)) atTop (𝓝 (V σ j)) :=
    chart_limit D (q.centered_layers hN hr hg (room_mesh j)) (q.basin hN (room_mesh j)) _ σ
  have h₂ (j : Fin n) : V ρ j+V (-ρ) j ≤ (2-1/130)*V 0 j :=
    q.compact_drop hN hr hg (room_mesh j) D hb hw' ht
  have h₃ : Z₀ (ξ • ρ)/C + Z₀ (-(ξ • ρ))/C - (2-ξ^2/1000)*(Z₀ 0/C) ≤ 0 := by
    apply test_limit (h₁ ρ) (h₁ (-ρ)) (h₁ 0) h₂ (by positivity : 0 ≤ 1.051*ξ^2)
    filter_upwards [eventually_gt_atTop (2*Fan.count (Arm d) r)] with m hm
    have he (σ : Axis d → ℝ) : gridAvg m (fun t => ∑ j, F σ j t) = Z₀ σ/C :=
      q.read_mass hN hn hx.tight.volume hm σ
    rw [← he,← he,← he]
    exact test_grid (X:=F (ξ • ρ)) (Y:=F (-(ξ • ρ))) (Z:=F 0)
      (fun j t => q.read_compare hN hr (room_mesh j) hg D ht hx hu' hs t) m
  rw [← add_div,← mul_div_assoc,← sub_div] at h₃
  rw [div_le_iff₀ (show 0 < C from q.angular_pos hN n),zero_mul] at h₃
  exact sub_nonpos.mp h₃

end Settings
end Tide
end Atlas
end Exciton
