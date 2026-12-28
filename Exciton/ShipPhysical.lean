module

public import Exciton.ShipArea
public import Exciton.Ferry

/-! Embedded microscopic pair fields, directed nearest-neighbor hops and interactions have their declared supports. -/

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

theorem ship_bond (hp : Function.Injective p) (x y : X) :
    ship hp (bondOp x y) = bondOp (p x) (p y) := by
  obtain ⟨M,h⟩ := place_exists (splitAtMap hp)
  exact faithful h.double (h.recovers (shipped hp _)) (h.lift x y)

theorem ferry_one (b : Bool) : Matched (ferry () b) := by
  rintro ⟨l,r⟩ ⟨l',r'⟩ h
  simp only [ferry,channel,kroneckerMap_apply,Matrix.map_apply] at h
  have hl := left_ne_zero_of_mul h
  have hr : bit () b r r' ≠ 0 := by simpa using right_ne_zero_of_mul h
  have hit (s t : Finset Unit) (hh : bit () b s t ≠ 0) :
      decide (() ∈ s) = b ∧ t = flipAt () s := by
    by_contra hn
    simp [bit,hn] at hh
  obtain ⟨h₁,rfl⟩ := hit _ _ hl
  obtain ⟨h₂,rfl⟩ := hit _ _ hr
  have h₃ : l = r := by
    ext x
    cases x
    simpa using h₁.trans h₂.symm
  subst r
  exact ⟨rfl,rfl⟩

namespace Based
variable {x y : Z}

omit [DecidableEq T] in
theorem pair (hx : j x ∈ s) (b : Bool) : Based j s (ferry x b) := by
  have hp : Function.Injective (fun _ : Unit => x) := fun _ _ _ => Subsingleton.elim ..
  rw [← ship_ferry hp () b]
  exact piece hp (fun _ => hx) (Or.inr (ferry_one b))

theorem bond (hx : j x ∈ s) (hy : j y ∈ s) : Based j s (bondOp x y) := by
  let p : Area j s → Z := Subtype.val
  let a : Area j s := ⟨x,hx⟩
  let b : Area j s := ⟨y,hy⟩
  have hp : Function.Injective p := Subtype.val_injective
  have hh : Conserves Finset.card (singleHop a b) := fun _ _ => singleHop_preserves
  have hu : Conserves counts (bondOp a b) :=
    (hh.cross (.one _)).add ((Conserves.one _).cross hh)
  have hv := piece hp (j:=j) (s:=s) (fun i => i.property) (Or.inl hu)
  rw [ship_bond] at hv
  exact hv

theorem edge (hx : j x ∈ s) (hy : j y ∈ s) (c : ℂ) : Based j s (singleLink x y c) :=
  (((bond hx hy).coeff c).plus ((bond hx hy).coeff c).adj).neg

end Based

end Embed

end Exciton
