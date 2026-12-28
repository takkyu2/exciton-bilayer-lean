module

public import Exciton.BundleComm

/-! Each term and each arbitrary phase contact preserves every original canonical sector. -/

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


def numberBlock (Z : Type) [Fintype Z] [DecidableEq Z] (m : ℕ) :=
  slot (X:=Z) m * (slot m)ᴴ

theorem sector_comm {A : Mat (Fock Z)} (ha : Conserves counts A) (m : ℕ) :
    Commute (numberBlock Z m) A := by
  have ht := congrArg Matrix.conjTranspose (keep_slot ha.adj m)
  rw [conjTranspose_mul,conjTranspose_mul,block_adj,conjTranspose_conjTranspose,
    conjTranspose_conjTranspose] at ht
  show _ * _ = _ * _
  rw [numberBlock,Matrix.mul_assoc,ht,← Matrix.mul_assoc,← keep_slot ha,Matrix.mul_assoc]

theorem keep_bond (m : ℕ) (z z' : Z) : Commute (numberBlock Z m) (bondOp z z') := by
  have hh : Conserves Finset.card (singleHop z z') := fun _ _ => singleHop_preserves
  exact sector_comm ((hh.cross (.one _)).add ((Conserves.one _).cross hh)) m

theorem keep_site (m : ℕ) (z : Z) : Commute (numberBlock Z m) (siteOp z) := by
  have hh : Conserves Finset.card (singleHop z z) := fun _ _ => singleHop_preserves
  exact ((keep_bond m z z).smul_right _).sub_right (sector_comm (hh.cross hh) m)

theorem keep_piece (m : ℕ) (p : X → Z) (g : Net X E) (U : ℝ) :
    Commute (isolated p g U) (numberBlock Z m) :=
  (isolate_comm g U (fun _ => keep_site m _) fun _ _ => keep_bond m _ _).symm

theorem keep_bundle {ι : Type} [DecidableEq ι] (m : ℕ) (α : R → ι) (g : Net Z R)
    (θ : R → ℝ) (i : ι) : Commute (bundle α g θ i) (numberBlock Z m) :=
  (comm_bundle (fun _ _ => keep_bond m _ _) (fun _ _ => keep_bond m _ _) θ).symm


end Embed

end Exciton
