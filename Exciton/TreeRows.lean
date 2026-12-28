module

public import Exciton.TreeNet
public import Exciton.TreeHopping

/-! The kernel equations from the actual hopping matrix, row by row. -/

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

namespace Tree
variable (S : Tree T K) {i j : T} {l : K} {p q : Option T} {v : Node T K → ℂ}


def Equations (v : Node T K → ℂ) :=
  (∀ i : T, (v (stem (some i)) + v (stem (S.parent i)) +
    ∑ l, if S.pin l = i then v (leaf l) else 0) = 0) ∧
  (∀ p : Option T, ((∑ i, if some i = p then v (joint i) else 0) +
    ∑ i, if S.parent i = p then v (joint i) else 0) = 0) ∧
  (∀ l : K, v (joint (S.pin l)) = 0)

theorem tree_kernel (ht : 0 < t) : hopping (S.net t) *ᵥ v = 0 ↔ S.Equations v := by
  rw [hop_zero (t:=t) (by intro i; rfl) ht]
  constructor
  · intro h
    refine ⟨fun i => ?_,fun p => ?_,fun l => ?_⟩
    · simpa [net,Fintype.sum_sum_type,Link,leaf,joint,stem,add_assoc] using h (joint i)
    · simpa [net,Fintype.sum_sum_type,Link,leaf,joint,stem] using h (stem p)
    simpa [net,Fintype.sum_sum_type,Link,leaf,joint,stem] using h (leaf l)
  rintro ⟨h₁,h₂,h₃⟩ ((p|l)|i)
  · simpa [net,Fintype.sum_sum_type,Link,leaf,joint,stem] using h₂ p
  · simpa [net,Fintype.sum_sum_type,Link,leaf,joint,stem] using h₃ l
  simpa [net,Fintype.sum_sum_type,Link,leaf,joint,stem,add_assoc] using h₁ i

end Tree

end Grove

end Exciton
