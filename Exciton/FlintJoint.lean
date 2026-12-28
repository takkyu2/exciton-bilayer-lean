module

public import Exciton.FlintFees
public import Exciton.FlintRegion

/-! Rotate the two joint matrices in a patch and discharge their physical and register phases. -/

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

open Reservoir
namespace Rime

open Flint Helix
variable (a : Point N → ℝ) {o : Point N} {i : BlockId s r N} {j : Rack d s r}
    {κ t F : ℝ} {x y z : ℂ} {O : Finset (Point N)} {θ : BlockId s r N → ℂ}
    {l : List (Event N)} {n : ℕ} {S : Finset (Beats (Event N) n)}

variable {B Q : Finset (Point N)} {ρ : Axis d → ℝ} {e : Event N} {P : Axis d → ℕ}

variable {a} {j₀ : BayPair h hu hw N} {I : Finset (BayPair h hu hw N)}
    {R : Finset (Place s r N)} {D : Scene h hu hw N}

open Census Fragments
variable (a) (D)

def gauge (h : Wide s r) (hu : 0 < U) (hw : 0 < w) :=
  Flint.joint (building h hu hw N) (lifts a) (basis h hu hw N)

theorem edge (hb : D.C = noneAt N) (Q : Finset (Point N)) :
    rotate (gauge a h hu hw) (D.edge Q) = (off a D).edge Q := by
  change rotate (Flint.pair (weight a h hu hw) (desk a h hu hw))
    (edgeRead h hu hw D.width D.C D.clock D.ψ D.θ Q) =
      edgeRead h hu hw D.width D.C D.clock D.ψ (move a D.θ) Q
  rw [hb,edgeRead,edgeRead,crossed,inner_step,
    (compatible a h hu hw).slice (initial a D.width D.clock D.θ)]

theorem in_body (hg : chart (side s r) D.ρ a (touches h hu hw Q))
    (hN : ∀ i, 3 ≤ N i) (I : Finset (BayPair h hu hw N)) :
    rotate (gauge a h hu hw) (D.replacement I Q + outerCopy (Fock (Sites s r N))
      (onsite (registers s r (touches h hu hw Q)) D.driverAt)) =
      (off a D).replacement I Q + outerCopy (Fock (Sites s r N))
        (onsite (registers s r (touches h hu hw Q)) (off a D).driverAt) := by
  rw [gauge,map_add,Scene.replacement,hg.edit hN,Flint.joint_out]
  exact congrArg (_ + ·) (congrArg (outerCopy (Fock (Sites s r N)))
    ((compatible a h hu hw).onsite (heat a h hu hw D.a D.F) _))

theorem phase_zero (h : Wide s r) (hu : 0 < U) (hw : 0 < w) :
    cellAngle h hu hw N 0 = 0 ∧ phaseAt h hu hw N 0 = 0 := by
  constructor
  · funext p; simp [cellAngle,Tile.cellPhase]
  funext p; simp [phaseAt,Tile.orientedPhase,Tile.straight]

end Rime

end Atlas
end Exciton
