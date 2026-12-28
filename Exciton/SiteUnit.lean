module

public import Exciton.WaveUnits

/-! One common system of commuting local spin matrix units, independent of the contact. -/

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

abbrev Spin (a : T) := Magnet.Band (D.piece a).left

def unit (a : T) (i j : D.Spin a) :=
  ship (D.piece a).injective (atom (D.piece a).positive i j)

omit [Fintype T] [DecidableEq T] in
theorem unit_star (a : T) (i j : D.Spin a) : (D.unit a i j)ᴴ = D.unit a j i := by
  rw [unit,unit,← ship_adj,atom,unit_adj]

omit [Fintype T] [DecidableEq T] in
theorem unit_times (a : T) (i j k l : D.Spin a) :
    D.unit a i j * D.unit a k l = if j = k then D.unit a i l else 0 := by
  unfold unit atom
  rw [← ship_mul,unit_mul (frame_unit _ _)]
  split <;> simp [ship_zero]

omit [Fintype T] [DecidableEq T] in
theorem unit_proj (a : T) : ∑ i, D.unit a i i = D.P a := by
  unfold unit atom
  rw [← ship_sum,unit_sum]
  exact (D.piece a).ship_proj

omit [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z] in
theorem split_sites (he : a ≠ c) :
    Function.Injective (Sum.elim (D.piece a).p (D.piece c).p) := by
  have hn (x : (D.piece a).X) (y : (D.piece c).X) :
      (D.piece a).p x ≠ (D.piece c).p y := fun h =>
    he ((D.label_p _ x).symm.trans ((congrArg D.label h).trans (D.label_p _ y)))
  rintro (x|y) (x'|y') h
  · exact congrArg Sum.inl ((D.piece a).injective h)
  · exact (hn x y' h).elim
  · exact (hn x' y h.symm).elim
  exact congrArg Sum.inr ((D.piece c).injective h)

omit [Fintype T] [DecidableEq T] in
theorem unit_commute (he : a ≠ c) (i j : D.Spin a) (k l : D.Spin c) :
    Commute (D.unit a i j) (D.unit c k l) :=
  pair_commute _ _ (D.split_sites he) ((atom_matched _ _ _).compatible (atom_matched _ _ _))
    ((atom_matched _ _ _).adj.compatible (atom_matched _ _ _).adj)

omit [Fintype T] [DecidableEq T] in
theorem external_commute (he : a ≠ c) (A : Mat (Fock (D.piece a).X)) (k : D.Spin c) :
    Commute (ship (D.piece a).injective A) (D.unit c k k) :=
  even_commute _ _ (D.split_sites he) (counts_shade (atom_counts _ _)) A

end Layout


end Embed

end Exciton
