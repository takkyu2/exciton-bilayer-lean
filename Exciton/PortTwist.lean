module

public import Exciton.PullOpposite
public import Exciton.PortPhase
public import Exciton.CellBudget
public import Exciton.PortGroup
public import Exciton.LogSpin

/-! The microscopic seam partition function with an arbitrary real counterflow twist equals the one on the tiled layout. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Tile

open Torus Magnet Cold Embed
open scoped ComplexOrder ComplexConjugate
variable {ι T : Type} [DecidableEq ι] [Fintype ι] [DecidableEq T] [Fintype T]
    {P N : ι → ℕ} [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
    {U h t : ℝ} {m n r k l p : ℕ} (D : Layout T (Point P) U)

variable {D} {ω : ℝ}

theorem Tiling.twisted (A : Tiling D t) (hN : ∀ i, 3 ≤ N i)
    (m : ℕ) (β h : ℝ) (ρ : ι → ℝ) :
    let w := repeatCell P N (weights D t h)
    let ψ := (stack D N).twist (fun e : Light D N => cellPhase P N ρ e.val)
    let S := fun i => P i * N i
    let ξ := seam S (angle S ρ)
    Exciton.Z (grid w) m U β ξ (-ξ) =
      Exciton.Z ((stack D N).assemble (loose D N) h) m U β ψ (-ψ) := by
  intro w ψ S ξ
  let φ := cellPhase P N ρ
  have hS : ∀ i, 3 ≤ S i := fun i => (hN i).trans (Nat.le_mul_of_pos_left _ (NeZero.pos _))
  have he : full ((stack D N).assemble (loose D N) h) U ψ (-ψ) = full (grid w) U φ (-φ) := by
    rw [show ψ = φ ∘ A.bonds hN from (A.pull_phase hN ρ).symm]
    exact A.as_full hN h φ (-φ)
  have hs (M) : (-β) • SoftTwist.turn m (ramp P N ρ) M = SoftTwist.turn m (ramp P N ρ) ((-β) • M) := by
    rw [← Complex.coe_smul,← map_smul,Complex.coe_smul]
  have hf := SoftTwist.turn_H (proper hS w) m U (ramp P N ρ) ξ
  rw [show ξ + grad (grid w) (ramp P N ρ) = φ from ramp_change _ _] at hf
  have hh : H ((stack D N).assemble (loose D N) h) m U ψ (-ψ) = H (grid w) m U φ (-φ) := by
    unfold H; rw [he]
  unfold Exciton.Z heat
  rw [hh,← hf,hs,SoftTwist.turn_trace]

omit [Fintype T] in
theorem direct_cap (D : Layout T (Point P) U) (N : ι → ℕ) [∀ i, NeZero (N i)] :
    (external D N).directGraph.Degree (incidenceBound P) := by
  intro a
  have he : (external D N).directGraph.starAt a = (external D N).graph.starAt a := by
    ext j
    rw [Links.in_star,Links.in_star]
    exact iff_of_eq (congrArg (fun s => a ∈ s)
      (show (external D N).directGraph.ends j = (external D N).graph.ends j from
        Finset.pair_comm _ _))
  rw [he]
  exact (external D N).cap (cap D N) a

end Tile

end Exciton
