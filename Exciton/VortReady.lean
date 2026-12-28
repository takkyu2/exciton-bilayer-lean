module

public import Exciton.VortTrim

/-! Extract a family of closed packets, leaving at most one legal unbounded packet. -/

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


def faithful (L M : List (Packet N)) :=
  ∀ f, restricted f → readout L f 0 = readout M f 0

structure Ready (B : ℕ) (D R : ℝ) (F : List (ℕ × Packet N)) (L : List (Packet N)) : Prop where
  frozen : Frozen B (lastStage N) D R F
  live : Live B (lastStage N) D R F L
  closed : ∀ i ∈ F, Cycle i.2.val.1
  short : L.length ≤ 1
  allowed : ∀ P ∈ L, legal P.val.1

theorem legal_of_frozen (hd : 2 ≤ Fintype.card ι) (ha : Coeff A) (hc : Cold B D R Λ)
    (hw : regular N) (h : Frozen B (lastStage N) D R F) (he : ∀ i ∈ F, Cycle i.2.val.1)
    (P : Packet N) (hp : P ∈ F.map Prod.snd) : legal P.val.1 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  obtain ⟨_,_,_,⟨u,_,hu,_⟩,_⟩ :=
    (h.good i hi).choice hd ha hc (h.ready i hi) (he i hi) hw (h.early i hi)
  exact ⟨u,hu⟩

theorem to_ready (hd : 2 ≤ Fintype.card ι) (ha : Coeff A) (hc : Cold B D R Λ)
    (hw : regular N) (h : Final B (lastStage N) D R M) :
    ∃ F L, Ready B D R F L ∧ faithful M (L++F.map Prod.snd) := by
  obtain ⟨F,L,rfl,hf,hl,hs⟩ := h
  obtain ⟨G,hg,he,hh⟩ := hf.trim hl
  have h₀ := hf.sub hg
  have h₁ := hl.sub hg
  by_cases hq : ∀ P ∈ L, legal P.val.1
  · exact ⟨G,L,⟨h₀,h₁,he,hs,hq⟩,hh⟩
  cases L with
  | nil => simp at hq
  | cons P L =>
    have hz : L = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hs; omega)
    subst L
    simp only [List.mem_singleton,forall_eq] at hq
    refine ⟨G,[],⟨h₀,⟨by simp,.nil,by simp⟩,he,by simp,by simp⟩,fun f h => ?_⟩
    exact (hh _ h).trans (drop_last h (legal_of_frozen hd ha hc hw h₀ he) hq)

end Exciton.Boreas.Vortex
