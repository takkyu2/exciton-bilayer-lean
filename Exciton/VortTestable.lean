module

public import Exciton.VortInfinite

/-! Discharge the finite ternary tests using the same positive mixture on disjoint seeds. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

open Real Filter
variable {U : Type} {B : ℕ} {D R : ℝ} {L : List (Packet N)} {f : Raw N → ℝ}
    {I : List (Point N)}

variable (d : Palette N U D R)


def testable (B : ℕ) (D R : ℝ) (f : Raw N → ℝ) :=
  ∀ L, (∀ P ∈ L, Good B 0 D R P) → L.Pairwise (fun P Q => apart P.all Q.all 0) →
    0 ≤ readout L f 0

theorem Palette.checks_of (h : testable B D R f) (hi : I.Nodup) :
    d.checks I f := by
  suffices ∀ L : List (Packet N), (∀ P ∈ L, Good B 0 D R P) →
      L.Pairwise (fun P Q => apart P.all Q.all 0) →
      (∀ P ∈ L, ∀ x ∈ I, x ∉ P.all) → d.checks I (readout L f) from
    this [] (by simp) .nil (by simp)
  induction I with
  | nil =>
    intro L hl ha _
    exact h _ hl ha
  | cons x I ih =>
    obtain ⟨hx,hi⟩ := List.nodup_cons.mp hi
    intro L hl ha hd
    rw [Palette.checks]
    refine ⟨ih hi L hl ha (fun P hp y hy => hd P hp y (List.mem_cons_of_mem x hy)),?_⟩
    intro t ht
    let P := d.packet x t
    have hp : P.all = {x} := by simp [P,Palette.packet,seed,Packet.all]
    have hg (Q) (hq : Q ∈ P::L) : Good B 0 D R Q := by
      rcases List.mem_cons.mp hq with rfl|he
      · exact d.good B x ht
      exact hl _ he
    have hh (Q) (hq : Q ∈ L) : apart P.all Q.all 0 := by
      rw [hp]
      intro u hu v hv
      rw [mem_singleton.mp hu]
      exact different (fun e => hd Q hq x (by simp) (e.symm ▸ hv))
    refine ih hi (P::L) hg (.cons hh ha) ?_
    intro Q hq y hy
    rcases List.mem_cons.mp hq with rfl|he
    · rw [hp,mem_singleton]
      exact fun e => hx (e ▸ hy)
    exact hd Q he y (List.mem_cons_of_mem x hy)

theorem Palette.pass (h : testable B D R f) (hi : I.Nodup) (hs : Summable (d.score I f)) :
    0 ≤ ∑' a, d.score I f a := d.nonneg (d.checks_of h hi) hs

end Exciton.Boreas.Vortex
