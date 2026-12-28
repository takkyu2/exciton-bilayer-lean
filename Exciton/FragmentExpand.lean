module

public import Exciton.FragmentSets

/-! Reindex marked regions together with the ordinary observational errors by their total support. -/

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

def groupSum (f : Finset K → Finset I) (g : Finset K → Finset E → ℂ)
    (D : Finset E → I → ℂ) (B : Finset I) (S : Finset E) :=
  ∑ P ∈ (allowed f B).powerset, g P S * ∏ i ∈ B \ f P, D S i

def dressed (f : Finset K → Finset I) (g : Finset K → Finset E → ℂ) (w : E → ℂ)
    (V : Finset E → I → ℂ) :=
  ∑ P : Finset K, ∑ S : Finset E, (∏ p ∈ S, w p) * (g P S * ∏ i ∈ (f P)ᶜ, V S i)

def item (w : E → ℂ) (a : I → E → ℂ) (F : Finset I → Finset E → ℂ)
    (B : Finset I) (S : Finset E) := (∏ p ∈ S, pulse w a B p) * F B S

omit [Fintype E] [DecidableEq E] [Fintype K] [DecidableEq K] in
theorem expand_free (A : Finset I) (u v : I → ℂ) :
    ∏ i ∈ Aᶜ, (u i + v i) =
      ∑ B ∈ univ.filter (fun B : Finset I => A ⊆ B),
        (∏ i ∈ B \ A, u i) * ∏ i ∈ Bᶜ, v i := by
  rw [prod_add]
  refine sum_bij' (fun T _ => A ∪ T) (fun B _ => B \ A) ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ => mem_filter.mpr ⟨mem_univ _,subset_union_left⟩
  · exact fun _ _ => mem_powerset.mpr fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2
  · intro T ht
    have he := mem_powerset.mp ht
    ext i
    have hi : i ∈ T → i ∉ A := fun h => mem_compl.mp (he h)
    simp only [mem_sdiff,mem_union]
    tauto
  · intro B hb
    exact union_sdiff_of_subset (mem_filter.mp hb).2
  intro T ht
  have he := mem_powerset.mp ht
  have hh : (A ∪ T) \ A = T := by
    ext i
    have hi : i ∈ T → i ∉ A := fun h => mem_compl.mp (he h)
    simp only [mem_sdiff,mem_union]
    tauto
  have hc : Aᶜ \ T = (A ∪ T)ᶜ := by ext; simp
  rw [hh,hc]

omit [Fintype E] [DecidableEq E] [Fintype I] in
theorem group_eq (h : Cover G f) (D : Finset E → I → ℂ) (g : Finset K → Finset E → ℂ)
    (B : Finset I) (S : Finset E) :
    groupSum f g D B S = ∑ P ∈ univ.filter (fun P => f P ⊆ B),
      g P S * ∏ i ∈ B \ f P, D S i := by
  unfold groupSum
  refine sum_congr ?_ fun _ _ => rfl
  ext P
  simp [h.fits]

end Fragments

end Exciton
