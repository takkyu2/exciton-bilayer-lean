module

public import Exciton.VortTail

/-! Verification of the gap and admissibility hypotheses for the residual lattice. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

variable {B k : ℕ} {D R Λ : ℝ} {A : ι → ℝ} {P : Packet N}
variable {b : Edges N} {u : Point N → ι → ℝ}
variable {F G H : List (ℕ × Packet N)} {L M : List (Packet N)} {Q : Packet N}
    {f : Raw N → ℝ} {v : Raw N} {q : Faces N}

variable {c : Row F → Point N} {e : Row F → Edges N}

variable {J : Type} [Fintype J] {a : ι}

open Real Glaze


variable (T : Tail L J)

def Tail.field (A : ι → ℝ) (Λ : ℝ) (j : J) := lift A Λ (T.edge j) (T.raw j).2

omit [DecidableEq ι] [Fintype ι] [∀ i, NeZero (N i)] in
theorem lift_zero (A : ι → ℝ) (Λ : ℝ) : lift A Λ (0 : Edges N) 0 = 0 := by
  apply wind_ext
  rintro (i|i|i) x <;> simp [lift]

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem Tail.field_base (A : ι → ℝ) (Λ : ℝ) : T.field A Λ T.base = 0 := by
  rw [Tail.field,T.zero,T.zeroEdge]; exact lift_zero ..

theorem Tail.active (h : Ready B D R F L) {j : J} (hj : j ≠ T.base) :
    ∃ P, Good B (lastStage N) D R P ∧ P.val = T.raw j ∧ P.fee = T.fee j ∧
    ∀ i ∈ F, distant i.1 i.2 P := by
  obtain ⟨P,hP,hv,hg⟩ := T.packet j hj
  have hd := h.live.good _ hP
  rcases hv with e|e
  · exact ⟨P,hd,e.symm,hg.symm,fun i hi => h.live.clear i hi P hP⟩
  exact ⟨P.flip,hd.flip,e.symm,hg.symm,fun i hi => h.live.clear i hi P hP⟩

theorem Tail.gap (h : Ready B D R F L) (ha : Coeff A) (hc : Cold B D R Λ) (hb : broad N) :
    Gap T.base (whole A N ∘ lattice A Λ (T.field A Λ)) T.fee (offsets A Λ (T.field A Λ)) := by
  refine hc.toColdEnough.gap (R:=R) ha hb _ _ _ (T.field_base A Λ) T.zeroFee ?_
  intro j hj
  obtain ⟨P,hp,he,hg,_⟩ := T.active h hj
  refine ⟨_,P,hp,hg.symm,?_⟩
  rw [Tail.field,recover_lift ha hc.positive,he]
  exact (T.integer j).realizes

theorem Tail.admissible (h : Ready B D R F L) (hc : Cold B D R Λ)
    (hs : Suite A Λ a F c e) (z : J × (ι → ℤ)) :
    Admissible A c (genAt F) (lattice A Λ (T.field A Λ) z) := by
  refine Admissible.add ?_ (flat_admissible A c (genAt F) _)
  by_cases hj : z.1 = T.base
  · rw [hj,T.field_base]; exact admissible_zero A c (genAt F)
  obtain ⟨P,hp,he,_,hg⟩ := T.active h hj
  have hw : realizes (T.edge z.1) P.val.1 univ := by
    rw [he]; exact (T.integer z.1).realizes
  intro i
  rw [Tail.field,← he]
  refine hp.zone_lift hw ?_ _ _
  intro y hy
  have ht := hg _ (F.get_mem i) _ (hs.inside i) y hy
  have hx := outer_radius (h.frozen.stage hc i).1
  change 256 * scale (stepAt F i) < distance (c i) y at ht
  unfold genAt
  omega

end Exciton.Boreas.Vortex
