module

public import Exciton.SiteUnit
public import Exciton.ShipRules

/-! Arbitrary local matrices commute with remote energies, counts and hopping terms. -/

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
variable {K K' : Change X Y Z} {D : Mat (Fock Y)}
variable {F : Matrix (Both X Y) (Fock Z) ℂ}

theorem bond_remote (hp : Function.Injective p) (ha : ∀ x, p x ≠ z)
    (hb : ∀ x, p x ≠ z') (A : Mat (Fock X)) :
    Commute (ship hp A) (bondOp z z') := by
  obtain ⟨M,h⟩ := place_exists (splitAtMap hp)
  let y : Rest p := ⟨z,rest ha⟩
  let y' : Rest p := ⟨z',rest hb⟩
  have hh := h.right y y'
  have hv : Through (doubleMap M) (lace (1:Mat (Fock X)) (bondOp y y')) (bondOp z z') := by
    rw [bondOp,← lace_right,liftField,bondOp,liftField]
    exact (channel_push hh .one).add (channel_push .one hh)
  have hw := h.recovers (shipped hp A)
  have he : Commute (pad (Rest p) A) (lace (1:Mat (Fock X)) (bondOp y y')) := by
    show _ * _ = _ * _
    simp only [pad,lace,Matrix.submatrix_mul_equiv,← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  have ht := hw.mul hv
  rw [he.eq] at ht
  exact faithful h.double ht (hv.mul hw)

theorem isolated_counts (hg : Proper g) (U : ℝ) :
    Conserves counts (isolated id g U) := by
  rw [isolate_id hg,Magnet.shifted]
  exact (atHalf_conserves hg U).sub ((Conserves.one _).smul _)

theorem mass_counts (X : Type) [Fintype X] [DecidableEq X] (b : Bool) :
    Conserves counts (species (Magnet.mass X) b) := by
  rw [species_diag]
  intro i j he
  by_cases hh : i = j
  · rw [hh]
  exact (he (by simp [hh])).elim

theorem counts_comm (V : Mat (Fock X)) (h : Conserves counts V) (b : Bool) :
    Commute V (species (Magnet.mass X) b) := by
  rw [species_diag]
  show _ * _ = _ * _
  ext i j
  rw [mul_diagonal,diagonal_mul,mul_comm]
  by_cases he : V i j = 0
  · simp [he]
  obtain ⟨hf,hs⟩ := Prod.mk.inj (h i j he)
  simp [kind,hf,hs]


end Embed

end Exciton
