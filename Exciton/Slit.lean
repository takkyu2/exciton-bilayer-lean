module

public import Exciton.LoopGraph

/-! Active sites on either side of a time cut. A short component cannot reach the seam. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Cascade

open Cold Magnet Virtual Circuit Defect Thermal Embed Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {I T ι : Type} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
    [Fintype ι] [DecidableEq ι] {n d L : ℕ} {G : Links T ι}
    {A B X : Mat I} {M Q : Fin n → Mat I}

variable {ℰ 𝒜 𝒟 : Finset (Fin n × T)} {o : Fin n × T} {j k : Fin n} {a : T}
open Classical

def touchesCut (u : Fin (n+1)) (j : Fin n) :=
  u.val = j.val ∨ u.val = j.val+1 ∨ (u.val = 0 ∨ u.val = n) ∧ depth j = 0

def slit (S : Finset (Fin n × T)) (u : Fin (n+1)) : Finset T :=
  univ.filter fun a => ∃ j, (j,a) ∈ S ∧ touchesCut u j

theorem slit_cyclic (S : Finset (Fin n × T)) : slit S 0 = slit S (Fin.last n) := by
  have h (j : Fin n) : touchesCut 0 j ↔ touchesCut (Fin.last n) j := by
    simp [touchesCut,depth]
    omega
  simp only [slit,h]

omit [DecidableEq ι] [Fintype ι] in
theorem slit_active (hA : 𝒜 ⊆ ℰ) (ha : (j,a) ∈ 𝒜) {u : Fin (n+1)}
    (hu : u = j.castSucc ∨ u = j.succ) :
    a ∈ slit (reach (root o) (loop G) ℰ) u ↔
      (j,a) ∈ reach (root o) (loop G) ℰ := by
  simp only [slit,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨k,hk,hc⟩
    by_cases h : k = j
    · rwa [h] at hk
    apply edge_mem hk (hA ha)
    right
    refine ⟨rfl,?_⟩
    simp only [touchesCut,depth] at hc ⊢
    rcases hu with rfl|rfl <;> simp only [Fin.val_castSucc,Fin.val_succ] at hc <;> omega
  intro h
  exact ⟨j,h,by rcases hu with rfl|rfl <;> simp [touchesCut]⟩

omit [DecidableEq ι] [Fintype ι] in
theorem short_slit (h : (reach (root o) (loop G) ℰ).card < depth o.1) :
    slit (reach (root o) (loop G) ℰ) 0 = ∅ := by
  let S := reach (root o) (loop G) ℰ
  obtain ⟨k,hk,hm⟩ := Weak.missing_level h (fun p => depth p.1)
  have hs : S ⊆ S.filter (fun p => k < depth p.1) := by
    apply reach_min
    intro p hp hn
    have hu : p ∈ S := reach_closed _ hp (near_mono (filter_subset _ _) hn)
    refine mem_filter.mpr ⟨hu,?_⟩
    have he := hm p hu
    rcases hn with he'|⟨q,hq,he'⟩
    · exact (show o = p from he') ▸ hk
    have ht := (mem_filter.mp hq).2
    rcases he' with ⟨hl,_⟩|⟨_,hl⟩
    · rwa [← hl]
    unfold depth at *
    omega
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨j,hj,hc⟩ := (mem_filter.mp ha).2
  have he := (mem_filter.mp (hs hj)).2
  simp [touchesCut,depth] at hc he
  omega


end Cascade

end Exciton
