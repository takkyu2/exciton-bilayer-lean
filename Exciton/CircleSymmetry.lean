module

public import Exciton.SymmetryHamiltonian

/-! Graph automorphisms on both layers preserve the physical pair correlation in a canonical sector. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Magnet
open Virtual
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {g : Net X E}
    {m n : ℕ} {x y : X} {L : Finset X}

theorem Symmetry.pair {σ : Equiv.Perm X} {τ : Equiv.Perm E}
    (hs : Symmetry g σ τ) (hp : Proper g) (m : ℕ) (U β : ℝ) (x y : X) :
    G g m U β 0 (σ x) (σ y) = G g m U β 0 x y := by
  obtain ⟨W,hw⟩ := symmetry_sector σ m
  let T := channel W W
  have ht : Tᴴ * T = 1 := channel_orth hw.unit hw.unit
  have hu : T * Tᴴ = 1 := (Matrix.mul_eq_one_comm_of_card_eq _ _ _ rfl).mpr ht
  have hb : Through T (block m (exciton (σ x) * (exciton (σ y))ᴴ))
      (block m (exciton x * (exciton y)ᴴ)) := by
    rw [block_exciton,block_exciton]
    simpa only [T,channel_bar,bar_O] using channel_push (hw.reads x y) (hw.reads x y)
  have he : block m (exciton (σ x) * (exciton (σ y))ᴴ) =
      T * block m (exciton x * (exciton y)ᴴ) * Tᴴ := by
    rw [← hb,Matrix.mul_assoc,hu,Matrix.mul_one]
  rw [G,G,heat,through_trace ((hw.hamiltonian hp hs U).real (-β)) he,ht,Matrix.one_mul]

end Magnet

end Exciton
