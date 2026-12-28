module

public import Exciton.BeatSeries

/-! Splitting each site into its angular value and an arbitrary local error. -/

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

def nearby (B : Finset I) := B.biUnion N

def Supported := (∀ i p, p ∉ N i → a i p = 1) ∧
    ∀ i S T, (∀ p ∈ N i, p ∈ S ↔ p ∈ T) → F S i = F T i

def pulse (B : Finset I) (p : E) := w p * ∏ i ∈ Bᶜ, a i p
def part (B : Finset I) (S : Finset E) :=
  (∏ p ∈ S, pulse w a B p) * ∏ i ∈ B, F S i

def inside (B : Finset I) := ∑ S ∈ (nearby N B).powerset, part w a F B S

def raw (G : Finset E → I → ℂ) :=
  ∑ S : Finset E, (∏ p ∈ S, w p) * ∏ i, G S i

omit [DecidableEq E] in
theorem into_parts (G : Finset E → I → ℂ)
    (hh : ∀ S i, F S i = G S i - b i * ∏ p ∈ S, a i p) :
    raw w G = ∑ B : Finset I, (∏ i ∈ Bᶜ, b i) * ∑ S : Finset E, part w a F B S := by
  have he (S : Finset E) (i : I) : G S i = F S i + b i * ∏ p ∈ S, a i p :=
    (sub_add_cancel _ _).symm.trans (by rw [hh])
  rw [raw]
  simp only [he,prod_add,powerset_univ,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun B _ => sum_congr rfl fun S _ => ?_
  simp only [part,pulse,prod_mul_distrib,sdiff_eq_inter_compl,univ_inter]
  rw [prod_comm (s:=Bᶜ) (t:=S)]
  ring

omit [Fintype E] in
theorem subsets_split {R : Type} [AddCommMonoid R] (G : Finset E → R) (hd : Disjoint A L) :
    ∑ S ∈ (A ∪ L).powerset, G S =
      ∑ S ∈ A.powerset, ∑ T ∈ L.powerset, G (S ∪ T) := by
  rw [← sum_product (f:=fun p : Finset E × Finset E => G (p.1 ∪ p.2))]
  refine sum_bij' (fun S _ => (S ∩ A,S ∩ L)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ => mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr inter_subset_right⟩
  · intro p hp
    obtain ⟨hs,ht⟩ := mem_product.mp hp
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp hs) (mem_powerset.mp ht))
  · intro S hs
    rw [← inter_union_distrib_left,inter_eq_left.mpr (mem_powerset.mp hs)]
  · rintro ⟨S,T⟩ hp
    obtain ⟨hs,ht⟩ := mem_product.mp hp
    have ha : S ⊆ A := mem_powerset.mp hs
    have hl : T ⊆ L := mem_powerset.mp ht
    simp only [union_inter_distrib_right,inter_eq_left.mpr ha,inter_eq_left.mpr hl,
      disjoint_iff_inter_eq_empty.mp (hd.mono_left ha),
      disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hl),empty_union,union_empty]
  · intro S hs
    rw [← inter_union_distrib_left,inter_eq_left.mpr (mem_powerset.mp hs)]

end Census

end Exciton
