module

public import Exciton.Ship

/-! The CAR inclusion is a unital complex star homomorphism on full bilayer matrices. -/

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

variable (hp : Function.Injective p) (D F : Mat (Fock X))

theorem ship_one : ship hp 1 = 1 := ship_eq hp fun _ _ _ _ => .one

theorem ship_zero : ship hp 0 = 0 := ship_eq hp fun _ _ _ _ => .zero

theorem ship_add : ship hp (D + F) = ship hp D + ship hp F :=
  ship_eq hp fun _ _ h k => (shipped hp D _ _ h k).add (shipped hp F _ _ h k)

theorem ship_mul : ship hp (D * F) = ship hp D * ship hp F :=
  ship_eq hp fun _ _ h k => (shipped hp D _ _ h k).mul (shipped hp F _ _ h k)

theorem ship_smul (z : ℂ) : ship hp (z • D) = z • ship hp D :=
  ship_eq hp fun _ _ h k => (shipped hp D _ _ h k).smul z

theorem ship_sum {I : Type} (s : Finset I) (D : I → Mat (Fock X)) :
    ship hp (∑ i ∈ s, D i) = ∑ i ∈ s, ship hp (D i) :=
  ship_eq hp fun _ _ h k => Through.sum s fun i _ => shipped hp (D i) _ _ h k

theorem ship_adj : ship hp Dᴴ = (ship hp D)ᴴ := by
  obtain ⟨M,h⟩ := place_exists (splitAtMap hp)
  have hd := h.recovers (shipped hp D)
  have hf := h.recovers (shipped hp Dᴴ)
  rw [← pad_adj] at hf
  exact faithful h.double hf (h.adj hd)

theorem ship_isolated (g : Net X E) (U : ℝ) :
    ship hp (isolated id g U) = isolated p g U := by
  obtain ⟨M,h⟩ := place_exists (splitAtMap hp)
  exact faithful h.double (h.recovers (shipped hp _)) (h.isolate _ _)

theorem Island.ship_proj (I : Island Z U) :
    ship I.injective (bandProj I.positive I.left) = I.proj := by
  obtain ⟨M,h⟩ := place_exists (splitAtMap I.injective)
  have hs := h.recovers (shipped I.injective (bandProj I.positive I.left))
  have ha := h.isolate I.f U
  have hk := projection_through (pad_well (band_well I.positive I.two I.major) _)
    I.done.well ha
  exact faithful h.double hs hk


end Embed

end Exciton
