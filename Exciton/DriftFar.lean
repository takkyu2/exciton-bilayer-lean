module

public import Exciton.DriftMass
public import Exciton.CirclePairs

/-! An absolute lower bound for the physical, fixed-number contrast at every separation. -/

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

theorem fine_layer (hd : Fintype.card (Axis d) = 3) (hr : P.ρ = 0) (hg : γ ≤ 1/10^94)
    (hp : phaseRoom ψ) (D : CoolingData P.coupling)
    (hb : Boreas.Vortex.broad N) (hw' : Boreas.Vortex.regular N) (y : Point N) :
    ∀ᶠ m : ℕ in atTop, Drift.Fine y m (q.weightAt hN hp) (1+1/400) := by
  have he : q.weightAt hN hp =
      lowWeight P.coupling (side s r) (q.basin hN hp).low := by
    funext t
    rw [weightAt,energy,hr,lowWeight,q.minimum_slope hN hp]
  rw [he]
  exact Drift.low_fine D hd hb hw' (q.centered_layers hN hr hg hp)
    (q.basin hN hp) (side s r) y

theorem fine_mass (hd : Fintype.card (Axis d) = 3) (hr : P.ρ = 0) (hg : γ ≤ 1/10^94)
    (hs : 128*(1+Real.pi*P.W) ≤ γ*Fintype.card (Point N)) (D : CoolingData P.coupling)
    (hb : Boreas.Vortex.broad N) (hw' : Boreas.Vortex.regular N) (y : Point N) :
    ∀ᶠ m : ℕ in atTop, Drift.Fine y m (density h hu hw 0 P.m P.β P.v P.κ₀) (1+1/200) := by
  let n := Fintype.card (Sites s r N) + 1
  have hn : Fintype.card (Sites s r N) < n := Nat.lt_succ_self _
  let : NeZero n := ⟨(Nat.zero_lt_of_lt hn).ne'⟩
  have he := Drift.fine_sum (fun j : Fin n => q.fine_layer hN hd hr hg (room_mesh j) D hb hw' y)
  filter_upwards [he] with m hm
  apply (hm.scale (q.angular_pos hN n).le).close _ (show 2053*γ ≤ 1/10000 by linarith only [hg])
  · intro t
    have hh := q.angular_sum hN hn hs t
    rw [hr] at hh
    exact hh
  exact fun t => mul_nonneg (q.angular_pos hN n).le (sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem contrast_far (hd : Fintype.card (Axis d) = 3) (hr : P.ρ = 0) (hg : γ ≤ 1/10^94)
    (hs : 128*(1+Real.pi*P.W) ≤ γ*Fintype.card (Point N)) (D : CoolingData P.coupling)
    (hb : Boreas.Vortex.broad N) (hw' : Boreas.Vortex.regular N)
    (ht : tested h hu hw 0 (N:=N) P.m P.β P.v P.κ₀ P.a P.F γ)
    (hm : P.m ≤ Fintype.card (Sites s r N)) {o u : Point N} (ho : o ≠ u) :
    1/2 ≤ contrast h w U P.β P.v P.κ₀ P.m o u true true := by
  obtain ⟨m,hL,hf⟩ := ((eventually_gt_atTop (2 * Fan.count (Arm d) r)).and
    (q.fine_mass hN hd hr hg hs D hb hw' (u-o))).exists
  let : NeZero m := ⟨(Nat.zero_lt_of_lt hL).ne'⟩
  obtain ⟨x,hx⟩ := hf.exists_pair ht.positive
  have h₁ := contrast_shift (w:=w) (U:=U) h hN P.m P.β P.v P.κ₀ o u (x-o) true true
  rw [show o+(x-o) = x by abel,show u+(x-o) = x+(u-o) by abel] at h₁
  have h₂ : x ≠ x+(u-o) := by
    intro he
    exact ho (sub_eq_zero.mp (add_left_cancel (show x+(u-o) = x+0 by rw [← he,add_zero]))).symm
  have h₃ := density_contrast h hu hw hN ht hL hm h₂ true true
  rw [h₁] at h₃
  linarith only [hx,(abs_le.mp h₃).2,hg]

end Settings
end Tide
end Atlas
end Exciton
