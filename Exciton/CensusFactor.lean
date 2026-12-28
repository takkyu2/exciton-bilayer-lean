module

public import Exciton.CensusBase

/-! Independence of error weights for disjoint clock neighborhoods. -/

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

variable {N a F}

omit [Fintype E] [Fintype I] [DecidableEq I] in
theorem covers (hi : i ∈ B) (hp : p ∈ N i) : p ∈ nearby N B :=
  mem_biUnion.mpr ⟨i,hi,hp⟩

omit [Fintype E] [Fintype I] in
theorem nearby_join (N : I → Finset E) (B C : Finset I) :
    nearby N (B ∪ C) = nearby N B ∪ nearby N C := by
  ext i
  simp [nearby]
  grind

namespace Supported

variable (h : Supported N a F)
include h

omit [Fintype E] in
theorem omit_set (hp : p ∉ nearby N C) :
    pulse w a (B ∪ C) p = pulse w a B p := by
  unfold pulse
  apply congrArg (w p * ·)
  refine prod_subset (compl_le_compl (show B ≤ B ∪ C from subset_union_left)) ?_
  intro i hi hn
  have hc : i ∈ C := by
    simp only [mem_compl,mem_union] at hi hn
    tauto
  exact h.1 i _ fun h' => hp (covers hc h')

omit [Fintype E] [Fintype I] [DecidableEq I] in
theorem blind (hd : Disjoint (nearby N B) T) (hi : i ∈ B) : F (S ∪ T) i = F S i := by
  apply h.2
  intro p hp
  simp [disjoint_left.mp hd (covers hi hp)]

omit [Fintype E] in
theorem part_mul (hd : Disjoint B C) (ht : Disjoint (nearby N B) T)
    (hs : Disjoint (nearby N C) S) (hst : Disjoint S T) :
    part w a F (B ∪ C) (S ∪ T) = part w a F B S * part w a F C T := by
  have hB : ∏ p ∈ S, pulse w a (B ∪ C) p = ∏ p ∈ S, pulse w a B p :=
    prod_congr rfl fun _ hp => h.omit_set w (disjoint_left.mp hs.symm hp)
  have hC : ∏ p ∈ T, pulse w a (B ∪ C) p = ∏ p ∈ T, pulse w a C p := by
    rw [union_comm]
    exact prod_congr rfl fun _ hp => h.omit_set w (disjoint_left.mp ht.symm hp)
  rw [part,prod_union hst,prod_union hd,hB,hC]
  rw [prod_congr (s₁:=B) rfl (fun i hi => h.blind (S:=S) ht hi)]
  have he : ∏ i ∈ C, F (S ∪ T) i = ∏ i ∈ C, F T i := by
    rw [union_comm]
    exact prod_congr rfl fun _ hi => h.blind hs hi
  rw [he,part,part,mul_mul_mul_comm]

omit [Fintype E] in
theorem independent (hd : Disjoint B C) (hc : Disjoint (nearby N B) (nearby N C)) :
    inside N w a F (B ∪ C) = inside N w a F B * inside N w a F C := by
  rw [inside,nearby_join,subsets_split _ hc,inside,inside,sum_mul]
  refine sum_congr rfl fun S hS => ?_
  rw [mul_sum]
  refine sum_congr rfl fun T hT => ?_
  exact h.part_mul w hd (hc.mono_right (mem_powerset.mp hT))
    (hc.symm.mono_right (mem_powerset.mp hS))
    (hc.mono (mem_powerset.mp hS) (mem_powerset.mp hT))

end Supported

end Census

end Exciton
