module

public import Exciton.CellCopies

/-! Exactly the edges joining distinct copies or distinct islands are weak. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Tile

open Torus Magnet Cold Embed
open scoped ComplexOrder ComplexConjugate
variable {ι T : Type} [DecidableEq ι] [Fintype ι] [DecidableEq T] [Fintype T]
    {P N : ι → ℕ} [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
    {U h t : ℝ} {m n r k l p : ℕ} (D : Layout T (Point P) U)

/-- The strong edges are exactly the induced edges of an island in the open cell. -/
def inside (e : Edge P) : Prop :=
  (e.1 e.2).val + 1 ≠ P e.2 ∧ D.label (tip e) = D.label e.1

open Classical in
def weights (t h : ℝ) (e : Edge P) := if inside D e then t else h

omit [DecidableEq T] [Fintype T] in
theorem same (hN : ∀ i, 3 ≤ N i) (x : Box P N) (i : ι) :
    (stack D N).label (tip (x,i)) = (stack D N).label x ↔ inside D (within P N x,i) := by
  simp only [label,internal_value,cell_tip,boundary_iff, Prod.mk.injEq]
  have he : tip (cell P N x,i) ≠ cell P N x :=
    proper hN (0 : Edge N → ℝ) (cell P N x,i)
  simp only [inside]
  split <;> simp [*,and_comm]

abbrev Light (N : ι → ℕ) [∀ i, NeZero (N i)] :=
  {e : Bond P N // (stack D N).label (tip e) ≠ (stack D N).label e.1}

def loose (N : ι → ℕ) [∀ i, NeZero (N i)] : Net (Box P N) (Light D N) where
  dst r := tip r.val
  src r := r.val.1
  amp _ := 1

omit [DecidableEq T] [Fintype T] in
theorem external (N : ι → ℕ) [∀ i, NeZero (N i)] :
    Embed.Crossing (stack D N).label (loose D N) := fun r => r.property

omit [Fintype T] in
theorem cap (N : ι → ℕ) [∀ i, NeZero (N i)] :
    Cap (stack D N).label (loose D N) (incidenceBound P) := by
  intro a
  let Q (f : Bond P N → Box P N) := univ.filter fun e : Light D N =>
    (stack D N).label (f e.val) = a
  have h (f : Bond P N → Box P N)
      (hf : ∀ i : ι, Function.Injective (fun x => f (x,i))) :
      (Q f).card ≤ (∏ i, P i) * Fintype.card ι := by
    rw [← card_point P,← Fintype.card_prod,← card_univ]
    apply card_le_card_of_injOn (fun e => (within P N (f e.val), e.val.2)) (fun _ _ => mem_univ _)
    rintro ⟨⟨x,i⟩,hx⟩ hu ⟨⟨y,j⟩,hy⟩ hv hxy
    obtain ⟨hw,hi⟩ := Prod.mk.inj hxy
    change i = j at hi
    subst j
    have he := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
    rw [label,label] at he
    exact Subtype.ext (Prod.ext (hf i (cell_ext (congrArg Prod.snd he) hw)) rfl)
  have hs : ports (stack D N).label (loose D N) a ⊆ Q Prod.fst ∪ Q tip := by
    intro e he
    have hc := (mem_filter.mp he).2
    rw [endpointSet,mem_insert,mem_singleton] at hc
    rcases hc with hc|hc
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hc.symm⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hc.symm⟩)
  rw [incidenceBound,two_mul]
  exact (card_le_card hs).trans ((card_union_le ..).trans
    (Nat.add_le_add (h Prod.fst (fun _ => Function.injective_id)) (h tip tip_inj)))


end Tile

end Exciton
