module

public import Exciton.OnePair
public import Exciton.CellBonds

/-! Orienting a component by an arbitrary edge mask preserves its connected bipartite structure. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas

open Torus Magnet Cold Embed Spread
variable {X E : Type} [DecidableEq X] [Fintype X] [Fintype E] {g : Net X E}
  {n : ℕ} {x y : X} {U : ℝ} {L : Finset X}

def direct (g : Net X E) (m : E → Bool) : Net X E where
  src e := if m e then g.src e else g.dst e
  dst e := if m e then g.dst e else g.src e
  amp := g.amp

variable (m : E → Bool)
omit [Fintype X] [Fintype E] in
theorem direct_next (h : nextTo g x y) : nextTo (direct g m) x y := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,by cases he : m i <;> simp [direct,he] <;> tauto⟩

omit [Fintype X] [Fintype E] in
theorem direct_walk (h : Walk g n x y) : Walk (direct g m) n x y := by
  induction h with
  | stay => exact .stay ..
  | step he _ hi => exact .step (direct_next m he) hi

omit [Fintype X] [Fintype E] in
theorem direct_connected (h : Connected g U) : Connected (direct g m) U := by
  refine ⟨fun i => ?_,h.positive,?_,h.repels⟩
  · have hi := h.proper i
    cases he : m i <;> simp [direct,he,hi,Ne.symm hi]
  intro x y
  obtain ⟨k,hk⟩ := h.linked x y
  exact ⟨k,direct_walk m hk⟩

omit [Fintype X] [Fintype E] in
theorem direct_alternating (h : Alternating g L) : Alternating (direct g m) L := by
  intro i
  cases he : m i <;> simp [direct,he,h i]

end Atlas

end Exciton
