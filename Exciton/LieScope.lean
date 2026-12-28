module

public import Exciton.LieWave

/-! Any nonvanishing word hitting a prescribed set has a nearby root. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Circuit

open Weak Virtual
open scoped ComplexOrder ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B C D P Q S : Mat I} {W : Matrix I J ℂ} {a b c d t : ℝ}
variable {E : Type} [Fintype E] {R V F : E → Mat I}
variable [DecidableEq E] {N : E → Finset E} {Δ : ℕ} {T : Finset E} {e : E}

omit [Fintype E] in
theorem Cover.avoids (h : Cover N) {j : E} (n : ℕ)
    (he : e ∉ wave N (n+1) T) (hj : j ∈ N e) : j ∉ wave N n T :=
  fun hu => he (mem_biUnion.mpr ⟨j,hu,h.swap _ _ hj⟩)

omit [Fintype E] in
theorem SparseTurns.avoids (h : SparseTurns R N Δ a) (hk : Cover N)
    (hs : Seen R T A) (n : ℕ) (u : Fin (n+1) → E) (U : Finset E)
    (ht : ∀ e ∈ T, e ∉ wave N n U) (hn : chain R u A ≠ 0) :
    ∀ i, u i ∉ U := by
  induction n generalizing T A with
  | zero =>
    intro i
    have hu : u 0 ∈ T := by
      by_contra hh
      exact hn (by rw [chain,hs.skip hh,chain_zero])
    rw [show i = 0 by omega]
    exact ht _ hu
  | succ n ih =>
    have hu : u 0 ∈ T := by
      by_contra hh
      exact hn (by rw [chain,hs.skip hh,chain_zero])
    have he := ht _ hu
    have ht' : ∀ i ∈ N (u 0) ∪ T, i ∉ wave N n U := by
      intro i hi
      rcases mem_union.mp hi with h'|h'
      · exact hk.avoids _ he h'
      exact fun hz => ht i h' (hk.stays _ _ hz)
    intro i
    refine Fin.cases (fun h' => he (hk.includes _ _ h')) ?_ i
    intro j
    rw [chain] at hn
    exact ih (hs.grow (h.shape _)) (Fin.tail u) ht' hn j

omit [Fintype E] in
theorem SparseTurns.scope (h : SparseTurns R N Δ a) (hk : Cover N)
    (hs : Seen R (N e) A) (n : ℕ) (u : Fin n → E) (U : Finset E)
    (ht : e ∉ wave N n U) (hn : chain R u A ≠ 0) : Disjoint (used e u) U := by
  rw [Finset.disjoint_left]
  intro i hi
  rcases mem_insert.mp hi with hi|hi
  · subst i
    exact fun he => ht (hk.includes _ _ he)
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  cases n with
  | zero => exact Fin.elim0 j
  | succ n => exact h.avoids hk hs n u U (fun _ hj => hk.avoids n ht hj) hn j


end Circuit

end Exciton
