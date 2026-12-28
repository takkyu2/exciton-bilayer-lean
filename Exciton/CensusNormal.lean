module

public import Exciton.CensusResum

/-! Factoring out the ideal gas without division by any site amplitude. -/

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

def weight (B : Finset I) := inside N w a F B / freeClocks w a (nearby N B)

def polynomial (W : Finset I → ℂ) := ∑ B : Finset I, (∏ i ∈ Bᶜ, b i) * W B

omit [Fintype E] in
@[simp] theorem empty_weight : weight N w a F ∅ = 1 := by
  simp [weight,nearby,inside,part,freeClocks]

variable {N w a F}

omit [Fintype E] in
theorem weight_mul (h : Supported N a F) (hd : Disjoint B C)
    (hc : Disjoint (nearby N B) (nearby N C)) :
    weight N w a F (B ∪ C) = weight N w a F B * weight N w a F C := by
  rw [weight,h.independent w hd hc,nearby_join,weight,weight,freeClocks,freeClocks,
    freeClocks,prod_union hc,div_mul_div_comm]

omit [Fintype E] [DecidableEq E] in
theorem free_ne (hp : ∀ p, 1 + pulse w a ∅ p ≠ 0) (S : Finset E) :
    freeClocks w a S ≠ 0 := prod_ne_zero_iff.mpr fun p _ => hp p

theorem expansion (h : Supported N a F) (G : Finset E → I → ℂ)
    (hh : ∀ S i, F S i = G S i - b i * ∏ p ∈ S, a i p)
    (hp : ∀ p, 1 + pulse w a ∅ p ≠ 0) :
    raw w G = freeClocks w a univ * polynomial b (weight N w a F) := by
  rw [h.resum w b G hh,polynomial,mul_sum]
  refine sum_congr rfl fun B _ => ?_
  have he := prod_mul_prod_compl (nearby N B) (fun p => 1 + pulse w a ∅ p)
  change freeClocks w a (nearby N B) * freeClocks w a (nearby N B)ᶜ =
      freeClocks w a univ at he
  rw [term,weight,← he]
  have hn := free_ne hp (nearby N B)
  field_simp

end Census

end Exciton
