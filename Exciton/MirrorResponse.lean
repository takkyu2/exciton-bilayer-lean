module

public import Exciton.MirrorHamiltonian
public import Exciton.MoveEnd
public import Exciton.Positivity

/-! Physical observables at the two complementary fillings on an arbitrary bipartite net. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Mirror
open Magnet
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {g : Net X E}
    {m n : ℕ} {x y : X} {L : Finset X}

variable (h : m+n = Fintype.card X)

include h

theorem partition (hp : Proper g) (hs : Alternating g L) (U β : ℝ) (A B : E → ℝ) :
    Z g m U β A B = Z g n U β A B := by
  rw [← Z_even hp n, Z, Z,← (invert h L).duplicate.trace,thermal h hp hs]

theorem response (hp : Proper g) (hs : Alternating g L) (U β : ℝ) (A B : E → ℝ) :
    curvature g m U β A B = curvature g n U β A B := by
  simp only [curvature,free,partition h hp hs]

theorem reversed (hp : Proper g) (hs : Alternating g L) (U β : ℝ)
    (A : E → ℝ) (hx : x ≠ y) :
    G g m U β A x y = G g n U β (-A) y x := by
  rw [G,G,Z_even hp,partition h hp hs,← (invert h L).duplicate.trace,map_mul,
    thermal h hp hs,observe h L hx]

theorem pair (hp : Proper g) (hs : Alternating g L) (U β : ℝ) (hx : x ≠ y) :
    (G g m U β 0 x y).re = (G g n U β 0 x y).re := by
  rw [reversed h hp hs U β 0 hx,neg_zero,Spread.G_symmetric]

end Mirror

end Exciton
