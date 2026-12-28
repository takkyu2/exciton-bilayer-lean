module

public import Exciton.TreeBlocks
public import Exciton.TreeWitness

/-! Explicit zero modes indexed by a component of the uncut ordinary edges. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Grove

open Fermi Cold Weak Magnet Virtual Spread
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {T K : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    {t U a b : ℝ}


namespace Blocks
variable {S : Tree T K} (G : Blocks S) {v : Node T K → ℂ}

def signAt (z : Option K) (p : Option T) : ℂ :=
  if G.label p = z then (-1 : ℂ) ^ S.height p else 0

def mode (z : Option K) : Node T K → ℂ :=
  Sum.elim (Sum.elim (G.signAt z) fun l =>
    -(G.signAt z (some (S.pin l)) + G.signAt z (S.parent (S.pin l)))) (fun _ => 0)

omit [Fintype T] [DecidableEq T] [Fintype K] in
@[simp] theorem mode_stem (z : Option K) (p : Option T) :
    G.mode z (stem p) = G.signAt z p := rfl

omit [Fintype T] [DecidableEq T] [Fintype K] in
@[simp] theorem mode_leaf (z : Option K) (l : K) :
    G.mode z (leaf l) =
    -(G.signAt z (some (S.pin l)) + G.signAt z (S.parent (S.pin l))) := rfl

omit [Fintype T] [DecidableEq T] [Fintype K] in
@[simp] theorem mode_joint (z : Option K) (i : T) : G.mode z (joint i) = 0 := rfl

theorem equations (z : Option K) : S.Equations (G.mode z) := by
  refine ⟨fun i => ?_,fun p => by simp,fun l => rfl⟩
  by_cases hi : i ∈ Set.range S.pin
  · obtain ⟨l,rfl⟩ := hi
    simp [S.distinct.eq_iff]
  have hn (l : K) : S.pin l ≠ i := fun h => hi ⟨l,h⟩
  simp [hn,signAt,G.same i hi,S.climbs,pow_succ]
  split <;> ring

theorem kernel (ht : 0 < t) (z : Option K) :
    hopping (S.net t) *ᵥ G.mode z = 0 := (S.tree_kernel ht).mpr (G.equations z)

omit [Fintype T] [DecidableEq T] [Fintype K] in
theorem norm_stem (z : Option K) (p : Option T) :
    ‖G.mode z (stem p)‖ = if G.label p = z then 1 else 0 := by
  simp [signAt,apply_ite norm,norm_pow]

omit [Fintype T] [DecidableEq T] [Fintype K] in
theorem norm_leaf (z : Option K) (l : K) :
    ‖G.mode z (leaf l)‖ ^ 2 =
      (if some l = z then (1 : ℝ) else 0) +
      (if G.label (S.parent (S.pin l)) = z then 1 else 0) := by
  by_cases he : some l = z
  · subst z
    simp [signAt,G.fresh,G.separate,norm_pow]
  by_cases hp : G.label (S.parent (S.pin l)) = z <;>
    simp [signAt,G.fresh,he,hp,norm_pow]

omit [Fintype T] [DecidableEq T] [Fintype K] in
theorem leaf_unit (l : K) : ‖G.mode (some l) (leaf l)‖ = 1 := by
  simp [signAt,G.fresh,G.separate,norm_pow]

end Blocks

end Grove

end Exciton
