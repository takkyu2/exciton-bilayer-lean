module

public import Exciton.VortRead

/-! Every label combination has the correct integer class, including the projected marks. -/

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

open Real


variable {p p' : Wind N} {v' : Raw N}

def lifts (A : ι → ℝ) (Λ : ℝ) (v : Raw N) (p : Wind N) :=
  ∃ b, represents v.1 b ∧ p = lift A Λ b v.2

section
omit [Fintype ι] [∀ i, NeZero (N i)]

theorem lifts.signed (h : lifts A Λ v p) (t : Label) :
    lifts A Λ (Vortex.signed v t) (Vortex.signed p t) := by
  obtain ⟨b,hb,rfl⟩ := h
  rw [signed_pair]
  refine ⟨_,hb.signed t,?_⟩
  rcases t with _|(_|_)
  · exact (lift_zero A Λ).symm
  · exact (lift_neg ..).symm
  rfl

omit [DecidableEq ι] in
theorem lift_add (A : ι → ℝ) (Λ : ℝ) (b b' : Edges N) (u u' : Point N → ι → ℝ) :
    lift A Λ (b+b') (u+u') = lift A Λ b u + lift A Λ b' u' := by
  apply wind_ext
  rintro (i|i|i) x <;> simp [lift] <;> ring

theorem lifts.add (h : lifts A Λ v p) (h' : lifts A Λ v' p') :
    lifts A Λ (v+v') (p+p') := by
  obtain ⟨b,hb,rfl⟩ := h
  obtain ⟨b',hb',rfl⟩ := h'
  exact ⟨_,hb.add hb',(lift_add ..).symm⟩

theorem lifts.sum {I : Type} (S : Finset I) (v : I → Raw N) (p : I → Wind N)
    (h : ∀ i, lifts A Λ (v i) (p i)) : lifts A Λ (∑ i ∈ S, v i) (∑ i ∈ S, p i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty]
    exact ⟨0,represents_zero,(lift_zero ..).symm⟩
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i).add ih

end

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem Tail.lifts (T : Tail L J) (A : ι → ℝ) (Λ : ℝ) (j : J) :
    lifts A Λ (T.raw j) (T.field A Λ j) :=
  ⟨T.edge j,T.integer j,rfl⟩

theorem Suite.lifts (h : Suite A Λ a F c e) (T : Tail L J) (j : J) (σ : Row F → Label) :
    lifts A Λ (T.raw j+rawBatch F σ) (T.field A Λ j + Bath.total (shifts A Λ F e) σ) := by
  refine (T.lifts A Λ j).add (Vortex.lifts.sum univ _ _ (fun i => ?_))
  exact (show Vortex.lifts A Λ (packAt F i).val
    (lift A Λ (e i) (packAt F i).val.2) from ⟨_,h.integer i,rfl⟩).signed (σ i)

end Exciton.Boreas.Vortex
