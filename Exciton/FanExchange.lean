module

public import Exciton.FanRates

/-! A single positive repulsion interval for all contacts of the given finite motif. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Grove

open Fermi Cold Weak Magnet Virtual
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {A : Type} [Fintype A] [DecidableEq A]
    {t U a b : ℝ} {s r : ℕ} [NeZero s] [NeZero r]

namespace Fan
variable (D : Fan A) {i j : A} {k : Fin (len s r)} {l : Fin (2*r)}

omit [DecidableEq A] in
theorem small_all {P : (i : A) → (U : ℝ) → 0 < U → Prop}
    (h : ∀ i, ∃ δ : ℝ, 0 < δ ∧ ∀ U : ℝ, ∀ hu : 0 < U, U ≤ δ → P i U hu) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U : ℝ, ∀ hu : 0 < U, U ≤ δ → ∀ i, P i U hu := by
  choose f hf he using h
  by_cases hn : (univ : Finset A).Nonempty
  · obtain ⟨i,_,hi⟩ := exists_min_image univ f hn
    exact ⟨f i,hf i,fun U hu hU j => he j U hu (hU.trans (hi j (mem_univ j)))⟩
  exact ⟨1,one_pos,fun _ _ _ i => (hn ⟨i,mem_univ i⟩).elim⟩

def Exchange (D : Fan A) (s r : ℕ) [NeZero s] [NeZero r] (ht : 0 < t) (hu : 0 < U) :=
  let w := Blocks.scaled (D.tree s r) ht hu
  let L := span A r
  s*L/2704 ≤ w (parallel (D.core s r)) ∧ w (parallel (D.core s r)) ≤ 16*s*L ∧
  ∀ i j, let x := endSite s r i
         let y := endSite s r j
         1/(256*s) ≤ w (Matrix.single x y 1) ∧ w (Matrix.single x y 1) ≤ 64/s ∧
         1/(128*s) ≤ w (doubleTip x y) ∧ w (doubleTip x y) ≤ 256/s

theorem same_U (hs : 8 ≤ s) (hc : Fintype.card A ≤ 6) (hi : ∃ k, D.base k = none)
    (ht : 0 < t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U : ℝ, ∀ hu : 0 < U, U ≤ δ → D.Exchange s r ht hu := by
  obtain ⟨a,ha,h₁⟩ := D.inner (r:=r) hs hc hi ht
  choose b hb h₂ using (fun i j => (D.outer (r:=r) hs hc hi ht i j).1)
  choose c hc' h₃ using (fun i j => (D.outer (r:=r) hs hc hi ht i j).2)
  obtain ⟨d,hd,he⟩ := small_all (P:=fun i U _ => ∀ j, U ≤ b i j ∧ U ≤ c i j)
    (fun i => small_all (P:=fun j U _ => U ≤ b i j ∧ U ≤ c i j)
      (fun j => ⟨min (b i j) (c i j),lt_min (hb i j) (hc' i j),fun _ _ h => le_min_iff.mp h⟩))
  refine ⟨min a d,lt_min ha hd,fun U hu h => ?_⟩
  obtain ⟨hu₁,hu₂⟩ := le_min_iff.mp h
  refine ⟨(h₁ U hu hu₁).1,(h₁ U hu hu₁).2,fun i j => ?_⟩
  obtain ⟨hk,hl⟩ := he U hu hu₂ i j
  exact ⟨(h₂ i j U hu hk).1,(h₂ i j U hu hk).2,h₃ i j U hu hl⟩

end Fan

end Grove

end Exciton
