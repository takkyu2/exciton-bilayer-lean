module

public import Exciton.CensusBound

/-! Small connected supports for elementary marks and localization of allowed subsets. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Fragments

open Census
variable {I E K : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    [Fintype K] [DecidableEq K] {G : I → Finset I} {A B C : Finset I}
    {f : Finset K → Finset I} {P Q : Finset K} {S T : Finset E}
    {N : I → Finset E} {a : I → E → ℂ} {w : E → ℂ}
    {g : Finset K → Finset E → ℂ} {D : Finset E → I → ℂ} {b : I → ℂ}
    {F : Finset I → Finset E → ℂ}

structure Cover (G : I → Finset I) (f : Finset K → Finset I) : Prop where
  empty : f ∅ = ∅
  join : ∀ P Q, f (P ∪ Q) = f P ∪ f Q
  alive : ∀ k, (f {k}).Nonempty
  separate : ∀ {B C}, Disjoint B C → Disjoint (nearby G B) C →
    ∀ k, f {k} ⊆ B ∪ C → f {k} ⊆ B ∨ f {k} ⊆ C

def allowed (f : Finset K → Finset I) (B : Finset I) :=
  univ.filter fun k => f {k} ⊆ B

namespace Cover
variable (h : Cover G f)
include h

omit [Fintype I] [Fintype K] in
theorem mono (hp : P ⊆ Q) : f P ⊆ f Q := by
  have he := h.join P Q
  rw [union_eq_right.mpr hp] at he
  exact subset_union_left.trans he.ge

omit [Fintype I] in
theorem fits : P ⊆ allowed f B ↔ f P ⊆ B := by
  constructor
  · induction P using Finset.induction_on with
    | empty => simp [h.empty]
    | @insert k P hk ih =>
      intro he
      rw [← singleton_union,h.join]
      exact union_subset (mem_filter.mp (he (mem_insert_self ..))).2
        (ih fun i hi => he (mem_insert_of_mem hi))
  intro hp k hk
  exact mem_filter.mpr ⟨mem_univ _,(h.mono (singleton_subset_iff.mpr hk)).trans hp⟩

omit [Fintype I] in
theorem allowed_empty : allowed f ∅ = ∅ := by
  refine eq_empty_of_forall_notMem fun k hk => ?_
  exact (h.alive k).ne_empty (subset_empty.mp (mem_filter.mp hk).2)

omit [Fintype I] in
theorem split_allowed (hd : Disjoint B C) (hs : Disjoint (nearby G B) C) :
    allowed f (B ∪ C) = allowed f B ∪ allowed f C := by
  ext k
  simp only [allowed,mem_filter,mem_univ,true_and,mem_union]
  exact ⟨h.separate hd hs k,fun he =>
    he.elim (fun h => h.trans subset_union_left) (fun h => h.trans subset_union_right)⟩

omit [Fintype I] in
theorem allowed_apart (hd : Disjoint B C) : Disjoint (allowed f B) (allowed f C) := by
  refine disjoint_left.mpr fun k hk hl => ?_
  obtain ⟨i,hi⟩ := h.alive k
  exact disjoint_left.mp hd ((mem_filter.mp hk).2 hi) ((mem_filter.mp hl).2 hi)

end Cover

end Fragments

end Exciton
