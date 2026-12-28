module

public import Exciton.DoubleWell
public import Exciton.KeepLocal

/-! Arbitrary embedded finite connected bipartite components with a common repulsion. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β : ℝ}

/-- Data of one strong component, including its placement in the physical lattice. -/
structure Island (Z : Type) (U : ℝ) where
  X : Type
  E : Type
  [nodes : Fintype X]
  [edges : Fintype E]
  [eq : DecidableEq X]
  p : X → Z
  injective : Function.Injective p
  f : Net X E
  left : Finset X
  positive : Connected f U
  two : Alternating f left
  major : leftᶜ.card ≤ left.card

attribute [instance] Island.nodes Island.edges Island.eq

namespace Island
variable (I : Island Z U)

def energy := bottom (atHalf_hermitian I.f U)
def gap := gapSize I.positive I.left
def localH := isolated I.p I.f U

omit [DecidableEq Z] [Fintype Z] in
theorem gap_pos : 0 < I.gap := (frame_floor I.positive I.two I.major).gap_pos

theorem placed : ∃ P S, Placed (fun z => z ∈ Set.range I.p) I.localH P S I.gap :=
  install I.injective I.positive I.two I.major

def proj := I.placed.choose
def sign := I.placed.choose_spec.choose

theorem done : Placed (fun z => z ∈ Set.range I.p) I.localH I.proj I.sign I.gap :=
  I.placed.choose_spec.choose_spec

theorem lower (hp : 0 < γ) (hg : γ ≤ I.gap) : Well I.localH I.proj γ :=
  decrease I.done.well hp hg

end Island

structure Layout (T Z : Type) (U : ℝ) where
  piece : T → Island Z U
  label : Z → T
  range : ∀ a z, z ∈ Set.range (piece a).p ↔ label z = a



end Embed

end Exciton
