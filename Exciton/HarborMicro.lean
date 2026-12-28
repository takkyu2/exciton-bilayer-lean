module

public import Exciton.HarborTrial
public import Exciton.ShoalEqual

/-! Normalize the canonical charged observable against the minimized scalar profile. -/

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

def chargedAt (hp : phaseRoom ψ) (i j : Point N) (b₁ b₂ : Bool) (t : Point N → ℝ) :=
  P.indicated hN t ψ (twinLetter i j b₁ b₂) *
    (P.ratioAt hN ψ t ((q.basin hN hp).low (Trails.slope t)):ℂ)

omit q in
theorem ratioAt_scale (P : Tide h hu hw N) (ψ : ℂ) (t : Point N → ℝ) (a : ℝ) :
    Real.exp a * P.ratioAt hN ψ t a = P.intensity hN ψ t / P.areaScale := by
  rw [ratioAt,← mul_div_assoc,mul_comm (Real.exp a),mul_div_mul_right _ _ (Real.exp_pos _).ne']

theorem share_wound (hp : phaseRoom ψ) (hx : |ξ| ≤ 1/4) (ha : Wound A t) :
    Real.exp (spread (P.reduced hN (noneAt N) ψ) ξ A) * P.branchShare hN ψ ξ t =
      Real.exp ((q.basin hN hp).low A) *
        P.ratioAt hN ψ t ((q.basin hN hp).low (Trails.slope t)) := by
  have he := q.branch_extend hN hp hx
  have hl := low_turn (q.basin hN hp) (fun x hx => (q.branch_extend hN hp hx).shift)
  rw [ha.eval he.shift,he.exact_on,ha.eval hl,branchShare,ratioAt_scale hN,ratioAt_scale hN]

variable (hp : phaseRoom ψ) (hs : 128*(1+Real.pi*P.W) ≤ γ*sizeR N)
include hp hs

theorem ratioAt_range (t : Point N → ℝ) :
    P.ratioAt hN ψ t ((q.basin hN hp).low (Trails.slope t)) ∈ Set.Icc (99/100:ℝ) 2 := by
  have hh := abs_le.mp (q.ratioAt_low hN hp hs t)
  constructor <;> linarith only [hh,q.upper]

theorem chargedAt_bound (i j : Point N) (b₁ b₂ : Bool) (t : Point N → ℝ) :
    ‖q.chargedAt hN hp i j b₁ b₂ t‖ ≤ 4 := by
  have he := norm_le_norm_sub_add (P.indicated hN t ψ (twinLetter i j b₁ b₂)) 1
  rw [norm_one] at he
  have hf : ‖P.indicated hN t ψ (twinLetter i j b₁ b₂)‖ ≤ 2 := by
    linarith only [he,q.twin_near hN hp hs t i j b₁ b₂,q.upper]
  have hh := q.ratioAt_range hN hp hs t
  rw [chargedAt,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    ((by norm_num : (0:ℝ) ≤ 99/100).trans hh.1)]
  exact (mul_le_mul hf hh.2 ((by norm_num : (0:ℝ) ≤ 99/100).trans hh.1) zero_le_two).trans_eq
    (by norm_num)

end Settings
end Tide
end Atlas
end Exciton
