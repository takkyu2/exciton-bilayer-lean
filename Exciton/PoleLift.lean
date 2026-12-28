module

public import Exciton.PoleSplit
public import Exciton.PoleShape

/-! The exact compression identities in the separated-island basis. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Fermi

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {X I J E : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype E] {g : Net X E} {L : Finset X}
    {x y z : X} {U t b γ a : ℝ} {A B C P : Mat I} {K M N : Mat (Finset X)} {H : Mat (Fock X)}

open Thermal
variable {m n k : ℕ} {D : Mat (Fock X)}

variable {Y R : Type} [Fintype Y] [DecidableEq Y] [Fintype R]
    {f : Net Y R} {O' : Finset Y} {C B' : Matrix X Y ℂ} {Q : Mat (Both X Y)}

variable {A₁ A₂ P₁ : Mat (Fock X)} {B₁ B₂ P₂ : Mat (Fock Y)}
    {δ ρ : ℝ}


theorem pair_cut (g : Net X E) (f : Net Y R) : Cut (pairFloor g f) :=
  twice_cut (pairBase_cut g f)

theorem slope_projection (hs : Alternating g L) (ks : Alternating f O') :
    pairFloor g f * pairSlope g f * pairFloor g f = squareLaw g f * pairFloor g f := by
  simp only [pairFloor_eq,pairSlope,square_eq,joined,Matrix.mul_add,Matrix.add_mul,
    lace_mul,Matrix.one_mul,Matrix.mul_one,single_form hs,single_form ks,(both_cut _).square]

def hopIn (C : Matrix X Y ℂ) := liftField (Virtual.bridge C)
def carry (g : Net X E) (f : Net Y R) (C : Matrix X Y ℂ) := liftField (narrow g f C)

theorem hop_projection (g : Net X E) (f : Net Y R) (C : Matrix X Y ℂ) :
    pairFloor g f * hopIn C * pairFloor g f = carry g f C * pairFloor g f :=
  twice_projection (pairBase_cut _ _) (narrow_project g f C)

theorem carry_comm (g : Net X E) (f : Net Y R) (C : Matrix X Y ℂ) :
    Commute (pairFloor g f) (carry g f C) := twice_comm (narrow_comm g f C)

theorem first_kill (hs : Alternating g L) (hr : Minimal g L) (f : Net Y R)
    (n : ℕ) (x : X) : diff (firstOcc g Y x) * twice (joinedPack g f L.card n) = 0 := by
  rw [first_diff,twice,joinedPack,lace_channel,lace_mul,full_deviation hs hr]
  simp [lace]

theorem last_kill (ks : Alternating f O') (kr : Minimal f O') (g : Net X E)
    (m : ℕ) (y : Y) : diff (lastOcc X f y) * twice (joinedPack g f m O'ᶜ.card) = 0 := by
  rw [last_diff,twice,joinedPack,lace_channel,lace_mul,empty_deviation ks kr]
  simp [lace]

theorem square_action (hs : Alternating g L) (hr : Minimal g L)
    (ks : Alternating f O') (kr : Minimal f O') (B : Matrix X Y ℂ) :
    squareLaw g f * (carry g f B)ᴴ * twice (joinedPack g f L.card O'ᶜ.card) =
      (carry g f (transport g f B))ᴴ * twice (joinedPack g f L.card O'ᶜ.card) := by
  have h₁ (x : X) : (firstOcc g Y x).IsHermitian := by
    rw [IsHermitian,firstOcc,conjTranspose_kronecker,conjTranspose_one,(occ_adj _ _).eq]
  have h₂ (y : Y) : (lastOcc X f y).IsHermitian := by
    rw [IsHermitian,lastOcc,conjTranspose_kronecker,conjTranspose_one,(occ_adj _ _).eq]
  unfold squareLaw carry
  rw [← ad_sum]
  simp only [lift_real,lift_add,lift_sum,conjTranspose_smul,star_trivial,conjTranspose_add,
    conjTranspose_sum,Matrix.smul_mul,Matrix.add_mul,Finset.sum_mul,
    square_back (first_kill hs hr f _ _) (h₁ _),square_back (last_kill ks kr g _ _) (h₂ _)]

end Fermi

end Exciton
