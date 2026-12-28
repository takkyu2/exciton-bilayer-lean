module

public import Exciton.LieWave

/-! A square of the closed degree suffices for disjoint contact neighborhoods. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Circuit

variable {E : Type} [DecidableEq E] {N : E → Finset E} {Δ : ℕ} {J : Finset E} {i j : E}

def Packed (N : E → Finset E) (J : Finset E) :=
  ∀ ⦃i⦄, i ∈ J → ∀ ⦃j⦄, j ∈ J → i ≠ j → Disjoint (N i) (N j)

omit [DecidableEq E] in
theorem Packed.subset {I : Finset E} (h : Packed N J) (hs : I ⊆ J) : Packed N I :=
  fun _ hi _ hj => h (hs hi) (hs hj)

omit [DecidableEq E] in
theorem Packed.far (h : Packed N J) (hc : Cover N)
    (hi : i ∈ J) (hj : j ∈ J) (hne : i ≠ j) : i ∉ N j :=
  disjoint_left.mp (h hi hj hne) (hc.here i)

theorem Packed.one (h : Packed N J) (hc : Cover N) (i : E) :
    (J ∩ N i).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro j hj k hk
  obtain ⟨hj',hj''⟩ := mem_inter.mp hj
  obtain ⟨hk',hk''⟩ := mem_inter.mp hk
  exact by_contra fun hn =>
    disjoint_left.mp (h hj' hk' hn) (hc.swap _ _ hj'') (hc.swap _ _ hk'')

theorem Cover.packing (hc : Cover N) (hd : ∀ i, (N i).card ≤ Δ) (S : Finset E) :
    ∃ J ⊆ S, Packed N J ∧ S.card ≤ J.card * Δ^2 := by
  classical
  let C := S.powerset.filter (Packed N)
  have he : ∅ ∈ C := by simp [C,Packed]
  obtain ⟨J,hj,hm⟩ := exists_max_image C Finset.card ⟨_,he⟩
  obtain ⟨hs,hp⟩ := mem_filter.mp hj
  have hjs := mem_powerset.mp hs
  refine ⟨J,hjs,hp,(card_le_card ?_).trans (wave_size hd 2 J)⟩
  intro i hi
  by_contra hn
  have hi' : i ∉ J := fun h => hn (hc.includes 2 J h)
  have ha (j) (hj : j ∈ J) : Disjoint (N i) (N j) := by
    refine disjoint_left.mpr ?_
    intro k hki hkj
    apply hn
    simp only [wave,mem_biUnion]
    exact ⟨k,⟨j,hj,hkj⟩,hc.swap _ _ hki⟩
  have hx : Packed N (insert i J) := by
    intro j hj k hk hne
    rcases mem_insert.mp hj with rfl|hj'
    · exact ha k ((mem_insert.mp hk).resolve_left (Ne.symm hne))
    rcases mem_insert.mp hk with rfl|hk'
    · exact (ha j hj').symm
    exact hp hj' hk' hne
  have hh := hm _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi hjs),hx⟩)
  rw [card_insert_of_notMem hi'] at hh
  omega

end Circuit

end Exciton
