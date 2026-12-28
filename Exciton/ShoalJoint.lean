module

public import Exciton.ShoalParts
public import Exciton.ShoalSector
public import Exciton.ShoalClip

/-! Extend the true joint reading using the continuous projection onto the error disk. -/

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

variable {ξ : ℝ} {i j : Point N} {b₁ b₂ : Bool} {t u : Point N → ℝ}
  {A B : Edge N → ℝ} {C : Point N → Option Letter}

variable {D : Point N → Option Letter} {θ φ : Point N → ℂ} {k : ℕ}

variable (P : Tide h hu hw N)

def jointAt (ψ : ℂ) (ξ : ℝ) (i j : Point N) (b₁ b₂ : Bool) (A : Edge N → ℝ) :=
  constrain (1/(10^14*Real.sqrt (sizeR N)))
    (P.bothAt hN ψ ξ i j b₁ b₂ A * (P.fluid hN ψ ξ A:ℂ))
    (P.indicated hN (rooted i A) ψ (twinLetter i j b₁ b₂) *
      (P.branchShare hN ψ ξ (rooted i A):ℂ))

theorem source_disk (hx : |ξ| ≤ 1/4) : ‖(ξ:ℂ)‖ ≤ 2 := by
  rw [Complex.norm_real,Real.norm_eq_abs]
  linarith

theorem signal_tol (N : Axis d → ℕ) [∀ i, NeZero (N i)] : 0 < 1/(10^14*Real.sqrt (sizeR N)) := by
  have := zero_lt_one.trans_le (sizeR_one N)
  positivity

namespace Settings
variable {P : Tide h hu hw N} (q : P.Settings K ε η γ)
include q hN

variable (hp : phaseRoom ψ) (hs : 128*(1+Real.pi*P.W) ≤ γ*sizeR N)
include hp hs

theorem rooted_share (i : Point N) (ha : Wound A t) (ξ : ℝ) :
    P.branchShare hN ψ ξ (rooted i A) = P.branchShare hN ψ ξ t := by
  refine ha.root (G:=P.branchShare hN ψ ξ) i ?_ ?_
  · intro x j
    have hh : P.reduced hN (noneAt N) ψ ξ (x+Pi.single j (2*Real.pi)) =
        P.reduced hN (noneAt N) ψ ξ x := by
      apply P.reduced_cycle hN
      intro o
      by_cases ho : o = j
      · right; simp [ho]
      left; simp [ho]
    rw [branchShare,branchShare,hh,ratioAt,ratioAt,q.intensity_periodic hN hp hs]
  intro x a
  have hh : P.reduced hN (noneAt N) ψ ξ (fun o => x o+a) = P.reduced hN (noneAt N) ψ ξ x :=
    P.rigid hN none_clear ψ ξ x a
  rw [branchShare,branchShare,hh,ratioAt,ratioAt,q.intensity_turn hN hp hs]

theorem mass_readings (hg : γ ≤ 1/10^94) (hx : |ξ| ≤ 1/4)
    (i j : Point N) (b₁ b₂ : Bool) :
    AngleReadings i j (P.fluid hN ψ ξ) (P.bothAt hN ψ ξ i j b₁ b₂)
      (P.jointAt hN ψ ξ i j b₁ b₂) := by
  have hz := source_disk hx
  have hb := q.fluid_bound hN hp hs hx
  refine ⟨q.fluid_size hN hp hs hx,hb,q.bothAt_real hN hp hz i j b₁ b₂ hg,
    q.bothAt_imag hN hp hz i j b₁ b₂ hg,fun A => (q.bothAt_close hN hp hz i j b₁ b₂ A).trans
      (by linarith only [hg]),?_,fun _ => constrain_bound (signal_tol N) _ _⟩
  have ht := rooted_continuous i
  refine constrain_cont (signal_tol N) ?_ ?_
  · exact (q.bothAt_cont hN hp hz i j b₁ b₂ hg).mul
      (Complex.continuous_ofReal.comp hb.continuous)
  exact ((q.indicated_cont hN hp hs (twin_clear i j b₁ b₂)).comp ht).mul
    (Complex.continuous_ofReal.comp ((q.trial_cont hN hp hx).comp ht))

end Settings
end Tide
end Atlas
end Exciton
