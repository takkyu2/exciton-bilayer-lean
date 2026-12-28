module

public import Exciton.FerryEntry

/-! Compressing the physical operators one island at a time, with no reference to ordering of spectator fermions. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β : ℝ}
variable {π : Z → T} {G : Links T ι} {g : Net Z R} {a : T} {i j : ι}
    {α : R → ι} {r : R} {θ : R → ℝ} {S : Mat (Finset Z)} {W : Mat (Fock Z)}

namespace Layout
variable (D : Layout T Z U)
variable {c : T}
variable {s : Finset T}
variable {M N : Mat (Fock Z)} {H H' : Mat D.Config}
variable {δ ϕ : ι → ℝ}
open Defect
variable {m k : ℕ} {ν η : ℝ}
variable {w x : ℝ} {V : ι → Mat (Fock Z)}
variable {K : ℕ}
variable {L p n : ℕ} {y : ℝ}

open Thermal
variable {u v τ : ℝ}
variable {C : ℝ}

def portOp (a : T) (x : (D.piece a).X) (b : Bool) :=
  ferry ((D.piece a).p x) b

def signal (a : T) (x : (D.piece a).X) (i j : D.Spin a) :=
  portEntry (D.piece a).positive x i j

omit [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z] in
theorem signal_pos (a : T) (x : (D.piece a).X) {i j : D.Spin a} (he : i.val = j.val+1) :
    0 < D.signal a x i j := port_strict _ _ he

omit [Fintype T] [DecidableEq T] in
theorem bring (a : T) (x : (D.piece a).X) (i j k l : D.Spin a) :
    D.unit a i j * D.portOp a x true * D.unit a k l =
      D.signal a x j k • D.unit a i l := by
  rw [unit,unit,unit,portOp,← ship_ferry (D.piece a).injective,← ship_mul,← ship_mul,
    ferry_unit,ship_smul]
  rfl

omit [Fintype T] [DecidableEq T] in
theorem take (a : T) (x : (D.piece a).X) (i j k l : D.Spin a) :
    D.unit a i j * D.portOp a x false * D.unit a k l =
      conj (D.signal a x k j) • D.unit a i l := by
  rw [unit,unit,unit,portOp,← ship_ferry (D.piece a).injective,← ship_mul,← ship_mul,
    ferry_reverse,ship_smul]
  rfl

omit [Fintype T] [DecidableEq T] in
theorem port_commute (he : a ≠ c) (x : (D.piece a).X) (b : Bool) (k : D.Spin c) :
    Commute (D.portOp a x b) (D.unit c k k) := by
  rw [portOp,← ship_ferry (D.piece a).injective]
  exact D.external_commute he _ k

omit [Fintype T] [DecidableEq T] in
theorem port_apart (ha : a ∉ s) (x : (D.piece a).X) (b : Bool) (u : D.Config) :
    Commute (D.portOp a x b) (D.units s u u) :=
  D.units_comm u u fun c hc =>
    D.port_commute (show a ≠ c from fun he => ha (he.symm ▸ hc)) x b _

end Layout

end Embed

end Exciton
