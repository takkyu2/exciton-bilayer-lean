module

public import Exciton.TreeRank

/-! Labelling the ordinary components after cutting every subdivision with a leaf. -/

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


structure Blocks (S : Tree T K) where
  label : Option T → Option K
  root : label none = none
  fresh : ∀ l, label (some (S.pin l)) = some l
  same : ∀ i, i ∉ Set.range S.pin → label (some i) = label (S.parent i)

namespace Blocks
variable {S : Tree T K} (G : Blocks S) {v : Node T K → ℂ}

def pivot (S : Tree T K) : Option K → Option T := Option.map S.pin

omit [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K] in
theorem precedes (p : Option T) : S.height (pivot S (G.label p)) ≤ S.height p := by
  suffices ∀ n, ∀ q, S.height q ≤ n → S.height (pivot S (G.label q)) ≤ S.height q from
    this _ _ le_rfl
  intro n
  induction n with
  | zero =>
    rintro (_|i) hi
    · rw [G.root]; exact le_rfl
    rw [S.climbs] at hi
    omega
  | succ n ih =>
    rintro (_|i) hi
    · rw [G.root]; exact le_rfl
    by_cases he : i ∈ Set.range S.pin
    · obtain ⟨l,rfl⟩ := he
      rw [G.fresh]; exact le_rfl
    rw [G.same i he,S.climbs]
    exact (ih _ (by rw [S.climbs] at hi; omega)).trans (Nat.le_succ _)

omit [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K] in
theorem separate (l : K) : G.label (S.parent (S.pin l)) ≠ some l := by
  intro he
  have ht := G.precedes (S.parent (S.pin l))
  rw [he,show pivot S (some l) = some (S.pin l) from rfl,S.climbs] at ht
  omega

omit [DecidableEq K] in
theorem same_norm (hv : S.Equations v) (p : Option T) :
    ‖v (stem p)‖ = ‖v (stem (pivot S (G.label p)))‖ := by
  suffices ∀ n, ∀ q, S.height q ≤ n →
      ‖v (stem q)‖ = ‖v (stem (pivot S (G.label q)))‖ from this _ _ le_rfl
  intro n
  induction n with
  | zero =>
    rintro (_|i) hi
    · rw [G.root]; rfl
    rw [S.climbs] at hi
    omega
  | succ n ih =>
    rintro (_|i) hi
    · rw [G.root]; rfl
    by_cases he : i ∈ Set.range S.pin
    · obtain ⟨l,rfl⟩ := he
      rw [G.fresh]; rfl
    rw [G.same i he,S.along hv i he,norm_neg]
    exact ih _ (by rw [S.climbs] at hi; omega)

def sites (z : Option K) := univ.filter (fun p => G.label p = z)
def exits (z : Option K) := univ.filter (fun l => G.label (S.parent (S.pin l)) = z)

end Blocks

end Grove

end Exciton
