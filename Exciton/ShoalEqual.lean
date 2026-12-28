module

public import Exciton.ShoalJoint

/-! The projection is inactive on physical fields, even after arbitrary windings. -/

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
theorem joint_error {M a b : ℝ} {f g : ℂ}
    (hp : 0 ≤ a) (hn : ‖g‖ ≤ 2) (hd : a*‖f-g‖ ≤ 984*γ/Real.sqrt M)
    (he : |b-a| ≤ 640*γ/Real.sqrt M) (hg : γ ≤ 1/10^94) (hm : 0 < M) :
    ‖f*(a:ℂ) - g*(b:ℂ)‖ ≤ 1/(10^14*Real.sqrt M) := by
  rw [show f*(a:ℂ) - g*(b:ℂ) = a*(f-g) - g*((b:ℂ)-a) by ring]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg hp,Real.norm_eq_abs]
  apply (add_le_add hd (mul_le_mul hn he (abs_nonneg _) zero_le_two)).trans
  have hq := Real.sqrt_pos.mpr hm
  field_simp
  linarith only [hg]

variable {ξ : ℝ} {i j : Point N} {b₁ b₂ : Bool} {t u : Point N → ℝ}
  {A B : Edge N → ℝ} {C : Point N → Option Letter}

variable {D : Point N → Option Letter} {θ φ : Point N → ℂ} {k : ℕ}

variable (hp : phaseRoom ψ) (hs : 128*(1+Real.pi*P.W) ≤ γ*sizeR N)
include hp hs

theorem jointAt_eq (hg : γ ≤ 1/10^94) (hx : |ξ| ≤ 1/4) (ha : Wound A t)
    (i j : Point N) (b₁ b₂ : Bool) :
    P.jointAt hN ψ ξ i j b₁ b₂ A = P.indicated hN t ψ (twinLetter i j b₁ b₂) *
      (P.branchShare hN ψ ξ t:ℂ) := by
  have ht := ha.root (G:=fun v => P.indicated hN v ψ (twinLetter i j b₁ b₂)) i
    (fun v o => q.indicated_periodic hN v o ψ _) (fun v a => q.indicated_turn hN v a ψ
      (twin_clear i j b₁ b₂))
  rw [jointAt,ht,q.rooted_share hN hp hs i ha]
  refine constrain_exact (signal_tol N) (joint_error (q.branchShare_nn hN hp hs _ _)
    (q.bothAt_norm hN hp (source_disk hx) i j b₁ b₂ A) ?_
      (q.fluid_near hN hp hs hg hx ha) hg (zero_lt_one.trans_le (sizeR_one N)))
  rw [q.bothAt_eq hN hp (source_disk hx) i j b₁ b₂ ha]
  exact q.trial_mark hN hp hs hx t i j b₁ b₂

end Settings
end Tide
end Atlas
end Exciton
