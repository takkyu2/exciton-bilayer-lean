module

public import Exciton.Sea

/-! A uniform neighborhood of the exact zero set of a continuous constraint. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Fermi

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {X I J E : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype E] {g : Net X E} {L : Finset X}
    {x y z : X} {U t b γ a : ℝ} {A B C P : Mat I} {K M N : Mat (Finset X)} {H : Mat (Fock X)}

variable {W D T S R Y V F : Mat I} {c r ε : ℝ}


open Metric

theorem compact_zero {Z : Type} [TopologicalSpace Z] {K : Set Z} (hk : IsCompact K)
    {q f : Z → ℝ} (hq : Continuous q) (hf : Continuous f)
    (hp : ∀ z ∈ K, 0 ≤ q z) (he : ∀ z ∈ K, q z = 0 → f z = 0) (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ K, q z ≤ δ → f z < ε := by
  let B := K ∩ {z | ε ≤ f z}
  have hb : IsCompact B := hk.inter_right (isClosed_le continuous_const hf)
  by_cases hn : B.Nonempty
  · obtain ⟨x,hx,ht⟩ := hb.exists_isMinOn hn hq.continuousOn
    have hx' : 0 < q x := by
      refine lt_of_le_of_ne (hp _ hx.1) fun h => ?_
      exact hε.not_ge ((show ε ≤ f x from hx.2).trans_eq (he x hx.1 h.symm))
    refine ⟨q x / 2,by positivity,fun z hz hq' => ?_⟩
    by_contra! h
    have hu : q x ≤ q z := ht (show z ∈ B from ⟨hz,h⟩)
    linarith
  exact ⟨1,one_pos,fun z hz _ => lt_of_not_ge fun h => hn ⟨z,hz,h⟩⟩

abbrev Box (I : Type) := ℝ × ℝ × Mat I × Mat I

def box (I : Type) [Fintype I] [DecidableEq I] (c r : ℝ) : Set (Box I) :=
  (Set.Icc 0 1) ×ˢ (Set.Icc 0 c) ×ˢ
    closedBall (0:Mat I) 1 ×ˢ closedBall (0:Mat I) r

theorem compact_box (I : Type) [Fintype I] [DecidableEq I] (c r : ℝ) :
    IsCompact (box I c r) :=
  isCompact_Icc.prod (isCompact_Icc.prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))

end Fermi

end Exciton
