module

public import Exciton.FragmentExpand

/-! Dependence on exchange clocks and factorization for the combined defects. -/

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

structure Marked (N : I → Finset E) (f : Finset K → Finset I)
    (g : Finset K → Finset E → ℂ) : Prop where
  empty : ∀ S, g ∅ S = 1
  restrict : ∀ P S T, (∀ p ∈ nearby N (f P), p ∈ S ↔ p ∈ T) → g P S = g P T
  mul : ∀ P Q S, Disjoint (f P) (f Q) → g (P ∪ Q) S = g P S * g Q S

structure Joint (G : I → Finset I) (N : I → Finset E)
    (F : Finset I → Finset E → ℂ) : Prop where
  empty : ∀ S, F ∅ S = 1
  restrict : ∀ B S T, (∀ p ∈ nearby N B, p ∈ S ↔ p ∈ T) → F B S = F B T
  mul : ∀ B C S, Disjoint B C → Disjoint (nearby G B) C → F (B ∪ C) S = F B S * F C S

omit [Fintype I] [Fintype E] [DecidableEq I] in
theorem nearby_mono (h : A ⊆ B) : nearby N A ⊆ nearby N B := by
  intro p hp
  obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
  exact mem_biUnion.mpr ⟨i,h hi,hp⟩

omit [Fintype I] in
theorem split_residual {A' : Finset I} (hd : Disjoint B C) (ha : A ⊆ B) (ha' : A' ⊆ C) :
    (B ∪ C) \ (A ∪ A') = B \ A ∪ C \ A' := by
  ext i
  have h₁ : i ∈ A → i ∈ B := fun h => ha h
  have h₂ : i ∈ A' → i ∈ C := fun h => ha' h
  have h₃ : i ∈ B → i ∉ C := fun h => disjoint_left.mp hd h
  simp only [mem_sdiff,mem_union]
  tauto

omit [Fintype I] [Fintype E] in
theorem joint_group (h : Cover G f) (k : Marked N f g) (hd : Supported N a D) :
    Joint G N (groupSum f g D) := by
  constructor
  · intro S
    simp [groupSum,h.allowed_empty,k.empty]
  · intro B S T ht
    refine sum_congr rfl fun P hp => ?_
    have ha := h.fits.mp (mem_powerset.mp hp)
    rw [k.restrict P S T (fun p hp => ht p (nearby_mono ha hp))]
    exact congrArg (_ * ·) (prod_congr rfl fun i hi =>
      hd.2 i S T fun p hp => ht p (mem_biUnion.mpr ⟨i,(mem_sdiff.mp hi).1,hp⟩))
  intro B C S hh hs
  rw [groupSum,h.split_allowed hh hs,subsets_split _ (h.allowed_apart hh),groupSum,groupSum,sum_mul]
  refine sum_congr rfl fun P hp => ?_
  rw [mul_sum]
  refine sum_congr rfl fun Q hq => ?_
  have ha := h.fits.mp (mem_powerset.mp hp)
  have hb := h.fits.mp (mem_powerset.mp hq)
  rw [k.mul _ _ _ (hh.mono ha hb),h.join,split_residual hh ha hb,
    prod_union (hh.mono sdiff_subset sdiff_subset),mul_mul_mul_comm]

end Fragments

end Exciton
