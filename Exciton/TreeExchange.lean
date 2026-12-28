module

public import Exciton.TreeCharge
public import Exciton.PortMirror
public import Exciton.PortTips

/-! Positive finite-U exchange controlled by the contact projected into the zero band. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Grove

open Fermi Cold Weak Magnet Virtual
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {T K : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    {t U a b : ℝ}


namespace Blocks
variable {S : Tree T K} (G : Blocks S) {v : Node T K → ℂ}

variable {C : Mat (Node T K)} {c d : ℝ}

/-- The reduced exchange, including the factor of half of the product of the widths. -/
def scaled (S : Tree T K) (ht : 0 < t) (hu : 0 < U) (C : Mat (Node T K)) :=
  scaledBond (S.connected ht hu) (S.connected ht hu)
    (majority_wins T K) (majority_wins T K) C

def Rates (S : Tree T K) (ht : 0 < t) (C : Mat (Node T K)) (c d : ℝ) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ U : ℝ, ∀ hu : 0 < U, U ≤ δ →
    c ≤ scaled S ht hu C ∧ scaled S ht hu C ≤ d

theorem control (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) (hw : G.Wide a) (hh : G.Short b)
    (hal : Aligned (majority T K) (majority T K) C 1)
    (hp : 0 < c) (hl : c ≤ sizeSq (restricted (S.net t) (S.net t) C))
    (hr : sizeSq (restricted (S.net t) (S.net t) C) ≤ d) :
    Rates S ht C (a*c/4) (2*b*d) := by
  have h₁ := G.min_weight ht hb hh
  have h₂ := G.top ht ha hw
  have hn : restricted (S.net t) (S.net t) C ≠ 0 := by
    intro h
    rw [h] at hl
    simp [sizeSq,hsPair] at hl
    exact hp.not_ge hl
  have hm := S.minimal ht
  obtain ⟨δ,hδ,he⟩ := exchange_scale (S.proper t) (S.alternating t) hm
    (S.proper t) (S.alternating t) hm hal (majority_wins T K) (majority_wins T K)
    (by positivity) (by positivity) h₁ h₁ h₂ h₂ hn
  refine ⟨δ,hδ,fun U hu hU => ?_⟩
  obtain ⟨h,h'⟩ := he U hU (S.connected ht hu) (S.connected ht hu)
  refine ⟨le_trans ?_ h,le_trans h' ?_⟩
  · field_simp; linarith
  field_simp; linarith

theorem bound (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) (hw : G.Wide a) (hh : G.Short b)
    {x : Node T K} (hx : x ∈ majority T K) :
    1/b ≤ weightAt (S.net t) x ∧ weightAt (S.net t) x ≤ 2/a :=
  ⟨G.bottom ht hb hh hx,G.top ht ha hw x⟩

end Blocks

end Grove

end Exciton
