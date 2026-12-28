module

public import Exciton.VortReject

/-! Deletion of the nonclosed members of a stopped family, at identical coefficients for every test. -/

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


theorem Frozen.sub (h : Frozen B n D R F) (e : G.Sublist F) : Frozen B n D R G :=
  ⟨fun i hi => h.good i (e.subset hi),fun i hi => h.ready i (e.subset hi),
    fun i hi => h.early i (e.subset hi),h.apart.sublist e⟩

theorem Live.sub (h : Live B n D R F L) (e : G.Sublist F) : Live B n D R G L :=
  ⟨h.good,h.apart,fun i hi => h.clear i (e.subset hi)⟩

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem distant.strict (h : distant n P Q) : apart P.sites Q.sites 2 :=
  apart.mono h (by have := scale_pos n; omega)

theorem Frozen.erase (h : Frozen B n D R (F++(m,P)::G)) (hl : Live B n D R (F++(m,P)::G) L)
    (hp : ¬Cycle P.val.1) (hf : restricted f) :
    readout (L++(F++(m,P)::G).map Prod.snd) f 0 =
    readout (L++(F++G).map Prod.snd) f 0 := by
  have hP : (m,P) ∈ F++(m,P)::G := by simp
  have he : (L++(F++(m,P)::G).map Prod.snd).Perm (P::(L++(F++G).map Prod.snd)) := by
    simp only [List.map_append,List.map_cons,← List.append_assoc]
    exact List.perm_middle
  rw [readout_perm he]
  apply drop_bad hf (h.good _ hP).cover hp
  intro Q hQ
  rcases List.mem_append.mp hQ with hQ|hQ
  · exact ⟨(hl.clear _ hP _ hQ).strict,(hl.good Q hQ).cover⟩
  obtain ⟨⟨a,S⟩,ha,rfl⟩ := List.mem_map.mp hQ
  have ht := List.pairwise_append.mp h.apart
  rcases List.mem_append.mp ha with ha|ha
  · exact ⟨(ht.2.2 _ ha _ (List.mem_cons_self ..)).2.strict,
      (h.good _ (List.mem_append_left _ ha)).cover⟩
  exact ⟨(List.pairwise_cons.mp ht.2.1).1 _ ha |>.2.strict.symm,
    (h.good _ (List.mem_append_right _ (List.mem_cons_of_mem _ ha))).cover⟩

theorem Frozen.trim (h : Frozen B n D R F) (hl : Live B n D R F L) :
    ∃ G : List (ℕ × Packet N), G.Sublist F ∧ (∀ i ∈ G, Cycle i.2.val.1) ∧
    ∀ f, restricted f → readout (L++F.map Prod.snd) f 0 =
      readout (L++G.map Prod.snd) f 0 := by
  induction hv : F.length using Nat.strong_induction_on generalizing F with
  | ind k ih =>
    by_cases he : ∀ i ∈ F, Cycle i.2.val.1
    · exact ⟨F,List.Sublist.refl _,he,fun _ _ => rfl⟩
    push Not at he
    obtain ⟨⟨m,P⟩,hp,he⟩ := he
    obtain ⟨U,V,rfl⟩ := List.mem_iff_append.mp hp
    have hu : (U++V).Sublist (U++(m,P)::V) :=
      (List.Sublist.refl U).append (List.sublist_cons_self ..)
    have hk : (U++V).length < k := by rw [← hv]; simp
    obtain ⟨G,hg,hg',hh⟩ := ih _ hk (h.sub hu) (hl.sub hu) rfl
    exact ⟨G,hg.trans hu,hg',fun f hf => (h.erase hl he hf).trans (hh _ hf)⟩

omit [Fintype ι] [∀ i, NeZero (N i)] in
theorem drop_last (h : restricted f) (hl : ∀ P ∈ L, legal P.val.1) (hp : ¬legal P.val.1) :
    readout (P::L) f 0 = readout L f 0 := by
  have hh := h.read hl
  have ha := hh P.val hp
  have he : ¬legal (-P.val).1 := fun hv => hp (by simpa using hv.neg)
  have hb := hh _ he
  simp only [readout,triSum,zero_add,zero_sub,ha,hb,add_zero,mul_zero]

end Exciton.Boreas.Vortex
