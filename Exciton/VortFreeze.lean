module

public import Exciton.VortExhaust

/-! Freeze exactly the old, light neutral groups, retaining the earlier support clearances. -/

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

structure Frozen (B n : ℕ) (D R : ℝ) (F : List (ℕ × Packet N)) : Prop where
  good : ∀ i ∈ F, Good B i.1 D R i.2
  ready : ∀ i ∈ F, i.2.ready B i.1
  early : ∀ i ∈ F, i.1 < n
  apart : F.Pairwise fun i j => j.1 ≤ i.1 ∧ distant j.1 j.2 i.2

def save (n : ℕ) (M : List (Packet N)) (F : List (ℕ × Packet N)) :=
  M.map (fun P => (n,P)) ++ F

omit [DecidableEq ι] [Fintype ι] [∀ i, NeZero (N i)] in
theorem save_map (n : ℕ) (M : List (Packet N)) (F : List (ℕ × Packet N)) :
    (save n M F).map Prod.snd = M ++ F.map Prod.snd := by
  simp [save,Function.comp_def]

theorem freeze (hf : Frozen B n D R F) (h : Live B n D R F (L++M))
    (hs : (L++M).Pairwise (distant n)) (hl : ∀ P ∈ L, ¬ P.ready B n)
    (hm : ∀ P ∈ M, P.ready B n) :
    Frozen B (n+1) D R (save n M F) ∧ Live B (n+1) D R (save n M F) (L.map Packet.next) := by
  obtain ⟨h₁,h₂,h₃⟩ := List.pairwise_append.mp hs
  have hg (P) (hP : P ∈ M) := h.good P (List.mem_append_right L hP)
  have ht (P) (hP : P ∈ L) := h.good P (List.mem_append_left M hP)
  refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hi
      exact hg _ hP
    exact hf.good _ hi
  · intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hi
      exact hm _ hP
    exact hf.ready _ hi
  · intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hi
      exact Nat.lt_succ_self _
    exact (hf.early _ hi).trans (Nat.lt_succ_self _)
  · rw [save,List.pairwise_append,List.pairwise_map]
    refine ⟨h₂.imp (fun h => ⟨le_rfl,Vortex.apart.symm h⟩),hf.apart,?_⟩
    intro i hi j hj
    obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hi
    exact ⟨(hf.early j hj).le,h.clear _ hj P (List.mem_append_right L hP)⟩
  · intro P hP
    obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp hP
    exact (ht Q hQ).next (hl _ hQ)
  · rw [List.pairwise_map]
    apply h₁.imp
    intro P Q he
    simp only [Packet.next,Packet.all,union_empty]
    exact Vortex.apart.mono he (by rw [scale_succ]; omega)
  intro i hi P hP
  obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp hP
  rcases List.mem_append.mp hi with hi|hi
  · obtain ⟨P,hP,rfl⟩ := List.mem_map.mp hi
    exact Vortex.apart.symm (h₃ Q hQ P hP)
  exact h.clear i hi Q (List.mem_append_left M hQ)

end Exciton.Boreas.Vortex
