module

public import Exciton.VortMixture

/-! Bookkeeping during a scale. Previous frozen supports, including their marks, stay outside. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


variable {B : ℕ} {D R : ℝ} {P Q S : Packet N}

variable {F G : List (ℕ × Packet N)} {L M : List (Packet N)} {W : List (Packet N) → Prop}

def distant (n : ℕ) (P Q : Packet N) := apart P.sites Q.sites (256*scale n)

structure Live (B n : ℕ) (D R : ℝ) (F : List (ℕ × Packet N))
    (L : List (Packet N)) : Prop where
  good : ∀ P ∈ L, Good B n D R P
  apart : L.Pairwise fun P Q => apart P.all Q.all (3*(scale n-1))
  clear : ∀ i ∈ F, ∀ P ∈ L, distant i.1 i.2 P

theorem Live.perm (h : Live B n D R F L) (e : L.Perm M) : Live B n D R F M :=
  ⟨fun _ hP => h.good _ (e.mem_iff.mpr hP),
    e.pairwise h.apart (fun h => h.symm),fun i hi P hP => h.clear i hi P (e.mem_iff.mpr hP)⟩

theorem Live.replace (h : Live B n D R F (P::Q::L)) (g : Good B n D R S)
    (ha : S.all ⊆ P.all ∪ Q.all) (hx : S.sites ⊆ P.sites ∪ Q.sites) :
    Live B n D R F (S::L) := by
  obtain ⟨hp,hq⟩ := List.pairwise_cons.mp h.apart
  obtain ⟨hq,hL⟩ := List.pairwise_cons.mp hq
  refine ⟨?_,.cons ?_ hL,?_⟩
  · intro a ha'
    rcases List.mem_cons.mp ha' with rfl|ha'
    · exact g
    exact h.good _ (by simp [ha'])
  · intro a ha'
    exact ((hp _ (List.mem_cons_of_mem _ ha')).left (hq _ ha')).sub ha (Subset.refl _)
  intro i hi a ha'
  rcases List.mem_cons.mp ha' with rfl|ha'
  · have hp : Vortex.apart i.2.sites P.sites (256*scale i.1) := h.clear i hi P (by simp)
    have hq : Vortex.apart i.2.sites Q.sites (256*scale i.1) := h.clear i hi Q (by simp)
    exact ((hp.symm.left hq.symm).symm).sub (Subset.refl _) hx
  exact h.clear i hi _ (by simp [ha'])

theorem Live.quartet (h : Live B n D R F (P::Q::L)) (hx : x ∈ P.sites) (hy : y ∈ Q.sites)
    (he : distance x y ≤ 256*scale n) :
    Live B n D R F (P.keep y::L) ∧ Live B n D R F (Q.keep x::L) ∧
    Live B n D R F (P.fuse Q n::L) ∧ Live B n D R F (P.fuse Q.flip n::L) := by
  have hd := (List.pairwise_cons.mp h.apart).1 Q (by simp)
  have hp := h.good P (by simp)
  have hq := h.good Q (by simp)
  have hm : meet P.sites Q.sites (256*scale n) := ⟨x,hx,y,hy,he⟩
  refine ⟨h.replace (hp.keep hy hd hx he) (Packet.keep_sub P hy) subset_union_left,
    (h.perm (.swap _ _ _)).replace (hq.keep hx hd.symm hy ((rev y x).trans_le he))
      (Packet.keep_sub Q hx) subset_union_left,
    h.replace (hp.fuse hq hd hm) (P.fuse_all Q n).subset (Subset.refl _),
    h.replace (hp.fuse hq.flip hd hm) (P.fuse_all Q.flip n).subset (Subset.refl _)⟩

omit [DecidableEq ι] [Fintype ι] [∀ i, NeZero (N i)] in
theorem find_pair {U : Packet N → Packet N → Prop} (h : ¬ L.Pairwise U) :
    ∃ P Q M, L.Perm (P::Q::M) ∧ ¬ U P Q := by
  induction L with
  | nil => exact False.elim (h .nil)
  | cons P L ih =>
    rw [List.pairwise_cons,not_and_or] at h
    rcases h with he|he
    · push Not at he
      obtain ⟨Q,hq,hpq⟩ := he
      obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hq
      exact ⟨P,Q,_,List.Perm.cons _ List.perm_middle,hpq⟩
    obtain ⟨Q,S,M,e,hh⟩ := ih he
    exact ⟨Q,S,P::M,(e.cons P).trans ((List.Perm.swap _ _ _).trans
      (List.Perm.cons _ (List.Perm.swap _ _ _))),hh⟩

end Exciton.Boreas.Vortex
