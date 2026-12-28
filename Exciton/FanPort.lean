module

public import Exciton.FanAxes
public import Exciton.SeaPort

/-! Uniform lower and upper bounds on every majority site port of the decorated arms. -/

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

def Ports (D : Fan A) (s r : ℕ) [NeZero s] [NeZero r] (ht : 0 < t) (hu : 0 < U) :=
  ∀ x ∈ majority (Shaft A s r) (Bud A r),
    let p := (port ((D.tree s r).connected ht hu)
      (majority_wins (Shaft A s r) (Bud A r)) x).re * span A r
    1/(10*s) ≤ p ∧ p ≤ 12/(5*s)

theorem all_ports (hs : 8 ≤ s) (hc : Fintype.card A ≤ 6) (hi : ∃ k, D.base k = none)
    (ht : 0 < t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U : ℝ, ∀ hu : 0 < U, U ≤ δ → D.Ports s r ht hu := by
  let L := majority (Shaft A s r) (Bud A r)
  let S := D.tree s r
  have hp : (0:ℝ) < s := by exact_mod_cast NeZero.pos s
  let P (x : ↥L) (U : ℝ) (hu : 0 < U) :=
    let p := (port (S.connected ht hu) (majority_wins (Shaft A s r) (Bud A r)) x.val).re * span A r
    1/(10*s) ≤ p ∧ p ≤ 12/(5*s)
  have he (x : ↥L) : ∃ δ : ℝ, 0 < δ ∧ ∀ U : ℝ, ∀ hu : 0 < U, U ≤ δ → P x U hu := by
    have hm := (D.blocks s r).bound ht hp (by positivity) (D.wide hi) (D.short hs hc)
      (show x.val ∈ majority (Shaft A s r) (Bud A r) from x.property)
    obtain ⟨δ,hδ,h⟩ := scaled_port (S.proper t) (S.alternating t) (S.minimal ht)
      (majority_wins _ _) x.property (by positivity) hm.1 hm.2
    refine ⟨δ,hδ,fun U hu hU => ?_⟩
    have hh := h U hU (S.connected ht hu)
    rw [spin_count,show 4/5*((1:ℝ)/(8*s)) = 1/(10*s) by ring,
      show (6:ℝ)/5*(2/s) = 12/(5*s) by ring] at hh
    exact hh
  obtain ⟨δ,hδ,h⟩ := small_all (P:=P) he
  exact ⟨δ,hδ,fun U hu hU x hx => h U hu hU ⟨x,hx⟩⟩

end Fan

end Grove

end Exciton
