module

public import Exciton.CellPhase
public import Exciton.TurnCurve

/-! Pull the distributed counterflow twist back to the weak edges. -/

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

namespace Tiling
variable {D} (A : Tiling D t) (hN : ∀ i, 3 ≤ N i)


include A hN

omit [Fintype T] [DecidableEq T] in
theorem pull_phase (r : ι → ℝ) :
    cellPhase P N r ∘ A.bonds hN =
      (stack D N).twist (fun e : Light D N => cellPhase P N r e.val) := by
  funext e
  cases e with
  | inr i => rfl
  | inl i =>
    let j := A.liftEdge N i
    change cellPhase P N r j = 0
    exact ite_eq_right (fun hw => boundary_weak D (mem_face.mpr hw) (A.resident N i))

theorem pull_opposite (h β : ℝ) (m : ℕ) (r : ι → ℝ) :
    let ψ := (stack D N).twist (fun e : Light D N => cellPhase P N r e.val)
    stiffness (repeatCell P N (weights D t h)) m U β r (-r) =
      curvature ((stack D N).assemble (loose D N) h) m U β ψ (-ψ) /
        (Fintype.card (Box P N):ℝ) := by
  intro ψ
  let S := fun i => P i * N i
  let φ := cellPhase P N r
  let w := repeatCell P N (weights D t h)
  have hS : ∀ i, 3 ≤ S i := fun i => (hN i).trans (Nat.le_mul_of_pos_left _ (NeZero.pos _))
  have he (s : ℝ) :
      full ((stack D N).assemble (loose D N) h) U (s • ψ) (s • -ψ) =
        full (grid w) U (s • φ) (s • -φ) := by
    have ht : ψ = φ ∘ A.bonds hN := (A.pull_phase hN r).symm
    rw [ht]
    exact A.as_full hN h (s • φ) (s • -φ)
  have hr : angle S (-r) = -angle S r := by funext i; simp [angle]
  change curvature (grid w) m U β (seam S (angle S r)) (seam S (angle S (-r))) / _ = _
  rw [hr,seam_neg,← SoftTwist.turn_curve (proper hS w) m U β (ramp P N r),ramp_change]
  change curvature (grid w) m U β φ (-φ) / _ = _
  simp only [curvature,free,Exciton.Z,heat,H,he]

end Tiling


end Tile

end Exciton
