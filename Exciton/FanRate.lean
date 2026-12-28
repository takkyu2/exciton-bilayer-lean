module

public import Exciton.FanResolved
public import Exciton.CoupledUnits

/-! Dimensionless frequency of the internal contact of two aligned trees. -/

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

open Coupled Filter Topology
variable {b₀ b₁ H₀ H₁ F ε : ℝ} {ht : 0 < t} {hu : 0 < U}

def count (A : Type) [Fintype A] (r : ℕ) := Fintype.card A * (2*r) + 1

theorem count_real (A : Type) [Fintype A] (r : ℕ) :
    (count A r:ℝ) = span A r := by simp [count,span]

theorem count_width (A : Type) [Fintype A] [DecidableEq A] (s r : ℕ) :
    count A r + (majority (Shaft A s r) (Bud A r))ᶜ.card =
      (majority (Shaft A s r) (Bud A r)).card := by
  rw [majority_card,minority_card,count,leaf_count]
  omega

def rateAt (s r : ℕ) [NeZero s] [NeZero r] (ht : 0 < t) (hu : 0 < U)
    (C : Mat (Site A s r)) :=
  let h := (D.tree s r).connected ht hu
  let hw := majority_wins (Shaft A s r) (Bud A r)
  (Virtual.bond h h hw hw C).re

def coreRate (s r : ℕ) [NeZero s] [NeZero r] (ht : 0 < t) (hu : 0 < U) :=
  D.rateAt s r ht hu (parallel (D.core s r))

theorem scale_eq (ht : 0 < t) (hu : 0 < U) (C : Mat (Site A s r)) :
    scaledRate (count A r) U (D.rateAt s r ht hu C) =
      Blocks.scaled (D.tree s r) ht hu C := by
  rw [scaledRate,Blocks.scaled,scaledBond,spin_count,count_real,span,rateAt]
  ring

theorem core_bounds (he : D.Exchange s r ht hu) :
    Central (count A r) U (D.coreRate s r ht hu) s := by
  constructor
  · rw [count_real,span]
    exact le_add_of_nonneg_left (by positivity)
  · exact_mod_cast NeZero.pos s
  · rw [coreRate,D.scale_eq,count_real]
    exact he.1
  rw [coreRate,D.scale_eq,count_real]
  exact he.2.1

theorem mirror_ne (s r : ℕ) : parallel (D.core s r) ≠ 0 := by
  intro he
  let z : Site A s r := .inl (.inl none)
  have hh := congrArg (fun M : Mat (Site A s r) => M z z) he
  simp [z,parallel,core] at hh

end Fan

end Grove

end Exciton
