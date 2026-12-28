module

public import Exciton.FragmentLocal
public import Exciton.CensusNormal

/-! Summing the exchange away from all marked cells and readout defects. -/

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

def insideOf (N : I → Finset E) (w : E → ℂ) (a : I → E → ℂ)
    (F : Finset I → Finset E → ℂ) (B : Finset I) :=
  ∑ S ∈ (nearby N B).powerset, item w a F B S

def activity (N : I → Finset E) (w : E → ℂ) (a : I → E → ℂ)
    (F : Finset I → Finset E → ℂ) (B : Finset I) :=
  insideOf N w a F B / freeClocks w a (nearby N B)

namespace Joint
variable (h : Joint G N F) (e : Supported N a D) (w : E → ℂ)
include h

omit [Fintype E] in
theorem blank (a : I → E → ℂ) : activity N w a F ∅ = 1 := by
  simp [activity,insideOf,nearby,freeClocks,item,h.empty]

include e

omit [Fintype E] in
theorem far (ht : Disjoint (nearby N B) T) (hs : S ⊆ nearby N B) :
    item w a F B (S ∪ T) = item w a F B S * ∏ p ∈ T, pulse w a ∅ p := by
  have hk : ∏ p ∈ T, pulse w a B p = ∏ p ∈ T, pulse w a ∅ p := by
    refine prod_congr rfl fun p hp => ?_
    simpa using e.omit_set w (B:=∅) (disjoint_left.mp ht.symm hp)
  have hm : F B (S ∪ T) = F B S :=
    h.restrict _ _ _ fun p hp => by simp [disjoint_left.mp ht hp]
  rw [item,prod_union (ht.mono_left hs),hm,hk,item,mul_right_comm]

theorem resum (B : Finset I) :
    ∑ S : Finset E, item w a F B S = insideOf N w a F B * freeClocks w a (nearby N B)ᶜ := by
  have he := subsets_split (item w a F B) (disjoint_compl_right (a:=nearby N B))
  rw [union_compl,powerset_univ] at he
  rw [he,insideOf,freeClocks,prod_one_add,sum_mul]
  refine sum_congr rfl fun S hS => ?_
  rw [mul_sum]
  exact sum_congr rfl fun T hT =>
    h.far e w (disjoint_compl_right.mono_right (mem_powerset.mp hT)) (mem_powerset.mp hS)

end Joint

end Fragments

end Exciton
