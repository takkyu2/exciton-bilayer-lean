module

public import Exciton.FragmentClock
public import Exciton.FragmentGroup

/-! Factorization on separated sets and the exact defect polynomial. -/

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

namespace Joint
variable (h : Joint G N F) (e : Supported N a D) (w : E → ℂ)
include h e

omit [Fintype E] in
theorem apart (hd : Disjoint B C) (hs : Disjoint (nearby G B) C)
    (hc : Disjoint (nearby N B) (nearby N C)) :
    insideOf N w a F (B ∪ C) = insideOf N w a F B * insideOf N w a F C := by
  rw [insideOf,nearby_join,subsets_split _ hc,insideOf,insideOf,sum_mul]
  refine sum_congr rfl fun S hS => ?_
  rw [mul_sum]
  refine sum_congr rfl fun T hT => ?_
  have ht := hc.mono_right (mem_powerset.mp hT)
  have hu := hc.symm.mono_right (mem_powerset.mp hS)
  have hB : ∏ p ∈ S, pulse w a (B ∪ C) p = ∏ p ∈ S, pulse w a B p :=
    prod_congr rfl fun _ hp => e.omit_set w (disjoint_left.mp hu.symm hp)
  have hC : ∏ p ∈ T, pulse w a (B ∪ C) p = ∏ p ∈ T, pulse w a C p := by
    rw [union_comm]
    exact prod_congr rfl fun _ hp => e.omit_set w (disjoint_left.mp ht.symm hp)
  have hb : F B (S ∪ T) = F B S :=
    h.restrict _ _ _ fun p hp => by simp [disjoint_left.mp ht hp]
  have hc' : F C (S ∪ T) = F C T :=
    h.restrict _ _ _ fun p hp => by simp [disjoint_left.mp hu hp]
  rw [item,prod_union (ht.mono_left (mem_powerset.mp hS)),hB,hC,h.mul _ _ _ hd hs,
    hb,hc',item,item,mul_mul_mul_comm]

omit [Fintype E] in
theorem disjoint_activity (hd : Disjoint B C) (hs : Disjoint (nearby G B) C)
    (hc : Disjoint (nearby N B) (nearby N C)) :
    activity N w a F (B ∪ C) = activity N w a F B * activity N w a F C := by
  rw [activity,h.apart e w hd hs hc,nearby_join,activity,activity,freeClocks,freeClocks,
    freeClocks,prod_union hc,div_mul_div_comm]

end Joint

theorem regroup (h : Cover G f) (k : Marked N f g) (hd : Supported N a D)
    (V : Finset E → I → ℂ)
    (he : ∀ S i, D S i = V S i - b i * ∏ p ∈ S, a i p)
    (hp : ∀ p, 1 + pulse w a ∅ p ≠ 0) :
    dressed f g w V =
      freeClocks w a univ * polynomial b (activity N w a (groupSum f g D)) := by
  rw [into_groups h w a g V he,polynomial,mul_sum]
  refine sum_congr rfl fun B _ => ?_
  have hh := prod_mul_prod_compl (nearby N B) (fun p => 1 + pulse w a ∅ p)
  change freeClocks w a (nearby N B) * freeClocks w a (nearby N B)ᶜ =
      freeClocks w a univ at hh
  rw [(joint_group h k hd).resum hd w,activity,← hh]
  have hn := free_ne hp (nearby N B)
  field_simp

end Fragments

end Exciton
