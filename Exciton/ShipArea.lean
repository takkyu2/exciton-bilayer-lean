module

public import Exciton.ShipAlgebra

/-! Exact tensor separation of two arbitrary spatial regions on the original Fock space. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {p : X → Z} {q : Y → Z} {u : X → Y}
    {A : Mat (Fock X)} {B C : Mat (Fock Z)} {D : Mat (Fock Y)}
variable {T : Type} [DecidableEq T] {j : Z → T} {s t : Finset T}

namespace Based

abbrev Area (j : Z → T) (s : Finset T) := {x // j x ∈ s}

theorem region (h : Based j s B) :
    ∃ A : Mat (Fock (Area j s)), ship Subtype.val_injective A = B := by
  induction h with
  | @piece X _ _ p hp hi A ha =>
    let u : X → Area j s := fun x => ⟨p x,hi x⟩
    have hu : Function.Injective u := fun _ _ hh => hp (congrArg Subtype.val hh)
    exact ⟨_,inside_ship hu Subtype.val_injective A⟩
  | one => exact ⟨1,ship_one _⟩
  | zero => exact ⟨0,ship_zero _⟩
  | plus _ _ hu hv =>
    obtain ⟨A,rfl⟩ := hu
    obtain ⟨D,rfl⟩ := hv
    exact ⟨_,ship_add _ A D⟩
  | times _ _ hu hv =>
    obtain ⟨A,rfl⟩ := hu
    obtain ⟨D,rfl⟩ := hv
    exact ⟨_,ship_mul _ A D⟩
  | coeff u _ hu =>
    obtain ⟨A,rfl⟩ := hu
    exact ⟨u • A,ship_smul _ A u⟩
  | heat _ hu =>
    obtain ⟨A,rfl⟩ := hu
    exact ⟨_,ship_exp _ A⟩

theorem separated (h : Based j s B) (k : Based j t C) (hd : Disjoint s t) :
    meanTrace (B * C) = meanTrace B * meanTrace C := by
  obtain ⟨A,rfl⟩ := h.region
  obtain ⟨D,rfl⟩ := k.region
  have hs : RangeIn j s (fun i : Area j s => i.val) := fun i => i.property
  have ht : RangeIn j t (fun i : Area j t => i.val) := fun i => i.property
  exact mean_pair _ _ (hs.split Subtype.val_injective Subtype.val_injective ht hd) _ _

theorem heat_split (h : Based j s B) (k : Based j t C) (hd : Disjoint s t)
    {V W : Mat (Fock Z)} (hv : Based j s V) (hw : Based j t W) :
    meanTrace (V * W * exp (B+C)) =
      meanTrace (V * exp B) * meanTrace (W * exp C) := by
  rw [Matrix.exp_add_of_commute _ _ (h.commute k hd),← Matrix.mul_assoc,Matrix.mul_assoc V W,
    (hw.commute h.heat hd.symm).eq,← Matrix.mul_assoc V,Matrix.mul_assoc (V*exp B)]
  exact (hv.times h.heat).separated (hw.times k.heat) hd

end Based

end Embed

end Exciton
