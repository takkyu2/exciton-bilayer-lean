module

public import Exciton.CensusFactor

/-! Resumming every clock not incident to an erroneous site before taking absolute values. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Census

variable {E I : Type} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
    {J K B C : Finset I} {S T A L : Finset E} {i : I} {p : E}

variable (N : I → Finset E) (w : E → ℂ) (a : I → E → ℂ)
    (F : Finset E → I → ℂ) (b : I → ℂ)

def freeClocks (S : Finset E) := ∏ p ∈ S, (1 + pulse w a ∅ p)
def term (B : Finset I) :=
  (∏ i ∈ Bᶜ, b i) * (inside N w a F B * freeClocks w a (nearby N B)ᶜ)

namespace Supported

variable {N a F} (h : Supported N a F)
include h

omit [Fintype E] in
theorem part_far (ht : Disjoint (nearby N B) T) (hs : S ⊆ nearby N B) :
    part w a F B (S ∪ T) = part w a F B S * ∏ p ∈ T, pulse w a ∅ p := by
  have hh := h.part_mul w (C:=∅) (B:=B) (by simp) ht (S:=S) (by simp [nearby]) (ht.mono_left hs)
  simpa only [union_empty,part,prod_empty,mul_one] using hh

theorem far_sum (B : Finset I) :
    ∑ S : Finset E, part w a F B S = inside N w a F B * freeClocks w a (nearby N B)ᶜ := by
  have he := subsets_split (part w a F B) (disjoint_compl_right (a:=nearby N B))
  rw [union_compl,powerset_univ] at he
  rw [he,inside,freeClocks,prod_one_add,sum_mul]
  refine sum_congr rfl fun S hS => ?_
  rw [mul_sum]
  exact sum_congr rfl fun T hT =>
    h.part_far w (disjoint_compl_right.mono_right (mem_powerset.mp hT)) (mem_powerset.mp hS)

theorem resum (G : Finset E → I → ℂ)
    (hh : ∀ S i, F S i = G S i - b i * ∏ p ∈ S, a i p) :
    raw w G = ∑ B : Finset I, term N w a F b B := by
  rw [into_parts w a F b G hh]
  simp only [term,h.far_sum]

end Supported

end Census

end Exciton
