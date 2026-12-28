module

public import Exciton.ReadOut

/-! Uniqueness of the local CAR inclusion without selecting an ordering of the other components. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y Z E R : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype E] [Fintype R]
    {p : X → Z} {q : Y → Z} {x x' : X} {y y' : Y} {z z' : Z}
    {g : Net X E} {f : Net Y R} {m n : ℕ} {U γ : ℝ}
    {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}
variable {e : X ⊕ Y ≃ Z} {M : Change X Y Z}

variable {δ θ : ℝ} {N : Major X Y} {s : X ⊕ Y → Z}
variable {V W S T : View X Z} {A : Mat (Fock X)} {B : Mat (Fock Z)}

theorem reaches (hp : Function.Injective p) (A : Mat (Fock X)) : ∃ B, Delivers p A B := by
  obtain ⟨M,h⟩ := place_exists (splitAtMap hp)
  exact ⟨_,h.complete A⟩

theorem Place.recovers (h : Place e M) (ht : Delivers (e ∘ Sum.inl) A B) :
    Through (doubleMap M) (pad Y A) B := by
  have hw (r : Fock Y) := in_order (pad_slice A r) (h.push (pad Y A))
  have hv (r : Fock Y) : Through (pull M r) A B := by
    rw [pull_rows]
    exact ht _ _ (h.row _) (h.row _)
  rw [rebuild h.pull_total hv,← rebuild h.pull_total hw]
  exact h.push (pad Y A)

theorem Delivers.unique {C : Mat (Fock Z)} (h : Delivers p A B) (hp : Function.Injective p)
    (k : Delivers p A C) : B = C := by
  obtain ⟨M,w⟩ := place_exists (splitAtMap hp)
  exact faithful w.double (w.recovers h) (w.recovers k)

def ship (hp : Function.Injective p) (A : Mat (Fock X)) := (reaches hp A).choose

theorem shipped (hp : Function.Injective p) (A : Mat (Fock X)) : Delivers p A (ship hp A) :=
  (reaches hp A).choose_spec

theorem ship_eq (hp : Function.Injective p) (ht : Delivers p A B) : ship hp A = B :=
  (shipped hp A).unique hp ht

theorem placed_ship (h : Place e M) (hp : Function.Injective (e ∘ Sum.inl)) (A : Mat (Fock X)) :
    ship hp A = corner (doubleMap M) (pad Y A) :=
  ship_eq hp (h.complete A)


end Embed

end Exciton
