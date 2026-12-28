module

public import Exciton.FanPort

/-! Local conclusions at the same parameters for the motif with two secondary arms. -/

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

variable {ι : Type} [DecidableEq ι] [Fintype ι] {x y : ι} (h : x ≠ y)

def SingleCost (D : Fan A) (s r : ℕ) [NeZero s] [NeZero r] (t U : ℝ) :=
  let T := Shaft A s r
  let K := Bud A r
  ∀ m n k : ℕ, Fintype.card T ≤ m → m ≤ Fintype.card T + 1 + Fintype.card K →
    n ≤ Fintype.card (Node T K) → k ≤ Fintype.card (Node T K) →
    (U/(32*s)) * |(n:ℝ)-k| ≤ centeredCost ((D.tree s r).net t) m n k U

set_option synthInstance.maxSize 512 in
include h in
theorem resolved (ht : 0 < t) (hs : 8 ≤ s) (hd : Fintype.card ι ≤ 3) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U : ℝ, ∀ hu : 0 < U, U ≤ δ →
      (axes h).SingleCost s r t U ∧ (axes h).Exchange s r ht hu ∧ (axes h).Ports s r ht hu := by
  obtain ⟨a,ha,h₁⟩ := charge (r:=r) h ht hs hd
  obtain ⟨b,hb,h₂⟩ := rates (r:=r) h ht hs hd
  obtain ⟨c,hc,h₃⟩ := (axes h).all_ports (r:=r) hs (arm_le hd) (main_x h) ht
  refine ⟨min a (min b c),by positivity,fun U hu hU => ?_⟩
  simp only [le_min_iff] at hU
  exact ⟨h₁ U hu hU.1,h₂ U hu hU.2.1,h₃ U hu hU.2.2⟩

end Fan

end Grove

end Exciton
