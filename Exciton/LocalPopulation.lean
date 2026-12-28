module

public import Exciton.SpinTrace
public import Exciton.SpinUnits

/-! Additivity of both original number operators under the physical CAR inclusions. -/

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

theorem population_ship (hp : Function.Injective p) (b : Bool) :
    ship hp (species (Magnet.mass X) b) =
      species (∑ x, singleHop (p x) (p x)) b := by
  apply ship_eq
  intro V W h k
  have hm {V : View X Z} (h : Reads p V) :
      Through V (Magnet.mass X) (∑ x, singleHop (p x) (p x)) :=
    Through.sum _ fun x _ => (h x true).mul (h x false)
  cases b
  · exact channel_push (hm h) .one
  exact channel_push .one (hm k)

theorem population_atom (h : Connected g U) (i j : Magnet.Band L) (b : Bool) :
    species (Magnet.mass X) b * atom h i j = (i.val:ℂ) • atom h i j := by
  ext s r
  rw [species_diag,diagonal_mul,Matrix.smul_apply,smul_eq_mul]
  by_cases he : atom h i j s r = 0
  · simp [he]
  obtain ⟨ha,hb⟩ := Prod.mk.inj (atom_support h i j he).1
  simp [kind,ha,hb]

variable {T₀ : Type} [Fintype T₀] [DecidableEq T₀]
namespace Layout
variable (D : Layout T₀ Z U)

def sizeAt (a : T₀) (b : Bool) :=
  ship (D.piece a).injective (species (Magnet.mass (D.piece a).X) b)

omit [Fintype T₀] [DecidableEq T₀] in
theorem size_unit (a : T₀) (i j : D.Spin a) (b : Bool) :
    D.sizeAt a b * D.unit a i j = (i.val:ℂ) • D.unit a i j := by
  rw [sizeAt,unit,← ship_mul,population_atom,ship_smul]

omit [DecidableEq T₀] in
theorem sizes (b : Bool) : ∑ a, D.sizeAt a b = species (Magnet.mass Z) b := by
  have ht : ∑ a, ∑ x, singleHop ((D.piece a).p x) ((D.piece a).p x) = Magnet.mass Z := by
    rw [← Fintype.sum_sigma']
    exact (Equiv.ofBijective D.atSite D.bijective).sum_comp (fun z => singleHop z z)
  simp_rw [sizeAt,population_ship]
  rw [← ht]
  ext i j
  cases b <;> simp [species,channel,Matrix.sum_apply,Finset.mul_sum,Finset.sum_mul]

end Layout


end Embed

end Exciton
