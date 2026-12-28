module

public import Exciton.TreeWitness

/-! The one-body equation directly on the physical hopping graph. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Fermi

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {X I J E : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype E] {g : Net X E} {L : Finset X}
    {x y z : X} {U t b γ a : ℝ} {A B C P : Mat I} {K M N : Mat (Finset X)} {H : Mat (Fock X)}

open Thermal
variable {m n k : ℕ} {D : Mat (Fock X)}

variable {Y R : Type} [Fintype Y] [DecidableEq Y] [Fintype R]
    {f : Net Y R} {O' : Finset Y} {C B' : Matrix X Y ℂ} {Q : Mat (Both X Y)}

variable {B₀ C₀ : Matrix X Y ℂ} {r s : ℝ}


theorem entry_step (x y z : X) (v : X → ℂ) :
    (step x y *ᵥ v) z = if x = z then v y else 0 := by
  by_cases he : x = z
  · subst z
    simp [step,mulVec,dotProduct,Matrix.single_apply,ite_mul]
  simp [step,mulVec,dotProduct,he]

theorem hopping_vertex (g : Net X E) (v : X → ℂ) (z : X) :
    (hopping g *ᵥ v) z = -∑ i,
      g.amp i • ((if g.dst i = z then v (g.src i) else 0) +
        if g.src i = z then v (g.dst i) else 0) := by
  rw [hopping,neg_mulVec,Matrix.sum_mulVec,Pi.neg_apply,Finset.sum_apply]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [smul_mulVec,add_mulVec,Pi.smul_apply,Pi.add_apply,entry_step,entry_step]

theorem hop_zero {v : X → ℂ} (ht : ∀ i, g.amp i = t) (hp : 0 < t) :
    hopping g *ᵥ v = 0 ↔ ∀ z : X,
      (∑ i, ((if g.dst i = z then v (g.src i) else 0) +
        if g.src i = z then v (g.dst i) else 0)) = 0 := by
  rw [funext_iff]
  simp only [hopping_vertex,ht,← Finset.smul_sum,Pi.zero_apply,neg_eq_zero,smul_eq_zero,
    hp.ne',false_or]

end Fermi

end Exciton
