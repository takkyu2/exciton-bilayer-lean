module

public import Exciton.TreeIndex

/-! Rooted trees with a bivalent subdivision on each edge and one extra leaf at each selected subdivision. -/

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


abbrev Node (T K : Type) := (Option T ⊕ K) ⊕ T
abbrev Link (T K : Type) := T ⊕ T ⊕ K

def stem (p : Option T) : Node T K := .inl (.inl p)
def leaf (l : K) : Node T K := .inl (.inr l)
def joint (i : T) : Node T K := .inr i

structure Tree (T K : Type) where
  parent : T → Option T
  height : Option T → ℕ
  climbs : ∀ i, height (some i) = height (parent i) + 1
  pin : K → T
  distinct : Function.Injective pin

def majority (T K : Type) [Fintype T] [Fintype K] [DecidableEq T] [DecidableEq K] :
    Finset (Node T K) := univ.image Sum.inl

@[simp] theorem stem_mem (p : Option T) : stem p ∈ majority T K := by
  simp [stem,majority]
@[simp] theorem leaf_mem (l : K) : leaf l ∈ majority T K := by
  simp [leaf,majority]
@[simp] theorem joint_out (i : T) : joint i ∉ majority T K := by
  simp [joint,majority]

theorem majority_card (T K : Type) [Fintype T] [Fintype K] [DecidableEq T] [DecidableEq K] :
    (majority T K).card = Fintype.card T + 1 + Fintype.card K := by
  simp [majority,card_image_of_injective _ Sum.inl_injective]

theorem minority_card (T K : Type) [Fintype T] [Fintype K] [DecidableEq T] [DecidableEq K] :
    (majority T K)ᶜ.card = Fintype.card T := by
  have he := card_add_card_compl (majority T K)
  simp [majority_card,Node] at he
  omega

theorem majority_wins (T K : Type) [Fintype T] [Fintype K] [DecidableEq T] [DecidableEq K] :
    (majority T K)ᶜ.card < (majority T K).card := by
  rw [majority_card,minority_card]
  omega

namespace Tree
variable (S : Tree T K)

def net (t : ℝ) : Net (Node T K) (Link T K) where
  src := Sum.elim (fun i => stem (some i)) (Sum.elim (fun i => stem (S.parent i)) leaf)
  dst := Sum.elim joint (Sum.elim joint (fun l => joint (S.pin l)))
  amp _ := t

omit [Fintype T] [Fintype K] [DecidableEq T] [DecidableEq K] in
theorem proper (t : ℝ) : Proper (S.net t) := by
  rintro (i | i | l) <;> simp [net,joint,leaf,stem]

theorem alternating (t : ℝ) : Alternating (S.net t) (majority T K) := by
  rintro (i | i | l) <;> simp [net,color]

end Tree

end Grove

end Exciton
