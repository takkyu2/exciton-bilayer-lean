module

public import Exciton.PoleCommutator
public import Exciton.PoleSquare

/-! Sum the local double commutators into the weighted one-body zero-mode matrix. -/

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


def weights (g : Net X E) := diagonal (fun i => (weightAt g i:ℂ)) * zeroBand g

theorem weighted_entry (g : Net X E) (x y : X) :
    weights g x y = (weightAt g x:ℂ) * zeroBand g x y := by rw [weights,diagonal_mul]

theorem weighted_adjoint (g : Net X E) (x y : X) :
    (weights g)ᴴ x y = zeroBand g x y * (weightAt g y:ℂ) := by
  rw [conjTranspose_apply,weighted_entry,star_mul]
  have he : star (zeroBand g y x) = zeroBand g x y :=
    congrArg (fun D => D x y) (zero_cut g).adj.eq
  simp [he]

theorem left_ad (g : Net X E) (f : Net Y R) (x : X) (C : Matrix X Y ℂ) :
    secondAd (firstOcc g Y x) (narrow g f C) =
    ∑ y, (weights g * C) x y • narrowBit g f x y := by
  unfold secondAd narrow
  simp only [map_sum,map_smul,first_move,smul_smul,weight_entry,Matrix.mul_apply,
    weighted_entry,Finset.sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun u _ => ?_
  congr 1
  ring

theorem right_ad (g : Net X E) (f : Net Y R) (y : Y) (C : Matrix X Y ℂ) :
    secondAd (lastOcc X f y) (narrow g f C) =
    ∑ x, (C * (weights f)ᴴ) x y • narrowBit g f x y := by
  unfold secondAd narrow
  simp only [map_sum,map_smul,last_move,smul_smul,weight_entry,mul_assoc,neg_mul_neg,
    Matrix.mul_apply,weighted_adjoint,Finset.sum_smul]

def transport (g : Net X E) (f : Net Y R) (C : Matrix X Y ℂ) :=
  (1/2:ℝ) • (weights g * C + C * (weights f)ᴴ)

theorem ad_sum (g : Net X E) (f : Net Y R) (C : Matrix X Y ℂ) :
    (1/2:ℝ) • ((∑ x, secondAd (firstOcc g Y x) (narrow g f C)) +
      ∑ y, secondAd (lastOcc X f y) (narrow g f C)) =
      narrow g f (transport g f C) := by
  simp only [left_ad,right_ad]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun y x => (C * (weights f)ᴴ) x y • narrowBit g f x y)]
  simp only [narrow,transport,Matrix.smul_apply,Matrix.add_apply,add_smul,
    smul_assoc,Finset.smul_sum,sum_add_distrib,smul_add]

end Fermi

end Exciton
