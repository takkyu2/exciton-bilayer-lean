module

public import Exciton.AllExchange
public import Exciton.SparseLower

/-! The general window for the one-dimer cell at any positive repulsion. -/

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

theorem sparse_exchange {a : ι} (hu : 0 < U) (ht : 0 < t) (hp : ∀ i, 3 ≤ P i)
    (hw : 0 < ω) (hs : 1 < ω * Fintype.card (Point P)) :
    ExchangeWindow P (sparse P a t) U ω := by
  have he : ((sparsePlan hu ht (split_origin hp a)).first:ℝ) < ω * Fintype.card (Point P) := by
    rw [one,Nat.cast_one]
    exact hs
  have hh := (loneTile hu ht hp a).exchange_window hu ht hw he
  rwa [show weights (sparsePlan hu ht (split_origin hp a)) t = sparse P a t by
    funext h; exact lone_weights hu ht hp a h] at hh

end Tile

end Exciton
