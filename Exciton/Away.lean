module

public import Exciton.SignHop

/-! Two distinct strong pieces commute. Contacts outside a component commute with its entire Hamiltonian. -/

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

variable {S T A B : Mat (Finset Z)} {D : Z → Prop} {W : Mat (Fock Z)}

theorem bond_adj (z z' : Z) : (bondOp z z')ᴴ = bondOp z' z := by
  rw [bondOp,bondOp,lift_adj,singleHop_adj]

theorem isolate_comm (g : Net X E) (U : ℝ)
    (hs : ∀ x, Commute W (siteOp (p x))) (hb : ∀ x y, Commute W (bondOp (p x) (p y))) :
    Commute W (isolated p g U) := by
  unfold isolated localEnergy path
  simp only [conjTranspose_sum,conjTranspose_smul,bond_adj]
  exact (((Commute.sum_right _ _ _ fun i _ => hs i).smul_right _).sub_right
    ((Commute.sum_right _ _ _ fun i _ => (hb _ _).smul_right _).add_right
      (Commute.sum_right _ _ _ fun i _ => (hb _ _).smul_right _))).sub_right
        ((Commute.one_right W).smul_right _)

theorem Signs.fixed (h : Signs D S) (g : Net X E) (U : ℝ)
    (hp : ∀ x x', D (p x) ↔ D (p x')) : Commute (doubled S) (isolated p g U) :=
  isolate_comm g U (fun x => h.on_site (p x)) fun x x' => h.same (hp x x')

theorem away_bond (g : Net X E) (U : ℝ) (ha : ∀ x, z ≠ p x) (hb : ∀ x, z' ≠ p x) :
    Commute (bondOp z z') (isolated p g U) :=
  isolate_comm g U (fun i => lift_rep (hop_hop (ha i) (ha i) (hb i) (hb i)))
    fun i j => lift_lift (hop_hop (ha i) (ha j) (hb i) (hb j))

theorem away_site (g : Net X E) (U : ℝ) (ha : ∀ x, z ≠ p x) :
    Commute (siteOp z) (isolated p g U) :=
  isolate_comm g U (fun i => rep_rep (hop_hop (ha i) (ha i) (ha i) (ha i)))
    fun i j => (lift_rep (hop_hop (ha i).symm (ha i).symm (ha j).symm (ha j).symm)).symm

theorem disjoint_isolated (g : Net X E) (f : Net Y R) (U : ℝ) (hp : ∀ x y, p x ≠ q y) :
    Commute (isolated p g U) (isolated q f U) :=
  (isolate_comm g U (fun x => (away_site f U (hp x)).symm)
    (fun x x' => (away_bond f U (hp x) (hp x')).symm)).symm


end Embed

end Exciton
