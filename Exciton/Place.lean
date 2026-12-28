module

public import Exciton.PartsHeat
public import Exciton.AllContacts

/-! Isolate an arbitrary subset of the actual Fock space while retaining all other modes. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y Z E R : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype E] [Fintype R]
    {p : X → Z} {q : Y → Z} {x x' : X} {y y' : Y} {z z' : Z}
    {g : Net X E} {f : Net Y R} {m n : ℕ} {U γ : ℝ}
    {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}

abbrev Rest (p : X → Z) := {z : Z // ¬ ∃ x, p x = z}

omit [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z] in
theorem rest {p : X → Z} {z : Z} (hz : ∀ x, p x ≠ z) : ¬ ∃ x, p x = z :=
  fun ⟨x,hx⟩ => hz x hx

def splitAtMap {p : X → Z} (hp : Function.Injective p) : X ⊕ Rest p ≃ Z :=
  (Equiv.sumCongr (Equiv.ofInjective p hp) (Equiv.refl (Rest p))).trans
    (Equiv.sumCompl fun z => ∃ x, p x = z)

abbrev Change (X Y Z : Type) := Matrix (Joined X Y) (Finset Z) ℂ

structure Place (e : X ⊕ Y ≃ Z) (M : Change X Y Z) : Prop where
  iso : Mᴴ * M = 1
  onto : M * Mᴴ = 1
  agree : ∀ i b, Through M (orders X Y i b) (bit (e i) b)

def relabel (e : X ⊕ Y ≃ Z) (z : Z) := orders X Y (e.symm z)

omit [Fintype Z] in
theorem relabel_car (e : X ⊕ Y ≃ Z) : Orbital.Canonical (relabel e) := by
  constructor
  · intro z b; exact (orders_car X Y).adj _ _
  intro i j b c
  simp only [relabel,(orders_car X Y).anti,e.symm.injective.eq_iff]

theorem place_exists (e : X ⊕ Y ≃ Z) : ∃ M : Change X Y Z, Place e M := by
  obtain ⟨M,hi,ho,hm⟩ := (relabel_car e).unitary (by
    simp [Fintype.card_finset,← Fintype.card_congr e,Fintype.card_sum,pow_add])
  refine ⟨M,hi,ho,?_⟩
  intro i b
  simpa only [Through,relabel,Equiv.symm_apply_apply] using hm (e i) b


end Embed

end Exciton
