module

public import Exciton.PoleCount

/-! Zero-energy creation is the exact free compression of a creation operator. -/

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


theorem low_odd (g : Net X E) (x y : X) :
    lowMode g x * lowMode g y + lowMode g y * lowMode g x = 0 := mode_odd ..

theorem low_car (g : Net X E) (x y : X) :
    (lowMode g x)ᴴ * lowMode g y + lowMode g y * (lowMode g x)ᴴ =
    zeroBand g x y • (1:Mat (Finset X)) := by
  rw [lowMode,lowMode,mode_car,(zero_cut g).adj.eq,(zero_cut g).square]

theorem low_parity (g : Net X E) (x : X) :
    parity X * lowMode g x = -(lowMode g x * parity X) := by
  change _ * (∑ i, zeroBand g i x • bit i true) = -((∑ i, zeroBand g i x • bit i true) * _)
  simp only [Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    parity_bit,smul_neg,Finset.sum_neg_distrib]

theorem low_parity_adj (g : Net X E) (x : X) :
    parity X * (lowMode g x)ᴴ = -((lowMode g x)ᴴ * parity X) := by
  have ht := congrArg Matrix.conjTranspose (low_parity g x)
  rw [conjTranspose_mul,conjTranspose_neg,conjTranspose_mul,parity_adj] at ht
  rw [ht,neg_neg]

theorem local_parity (g : Net X E) (x : X) : Commute (localOcc g x) (parity X) := by
  show _ * _ = _ * _
  rw [localOcc,← Matrix.mul_assoc (parity X),low_parity,Matrix.neg_mul,
    Matrix.mul_assoc _ (parity X),low_parity_adj,Matrix.mul_neg,neg_neg,Matrix.mul_assoc]

theorem low_adj_comm (g : Net X E) (x : X) : Commute (occupied g) (lowMode g x)ᴴ := by
  simpa only [Commute,SemiconjBy,conjTranspose_mul,(occupied_cut g).adj.eq] using
    congrArg Matrix.conjTranspose (lowMode_comm g x).eq.symm

theorem compress_bit (g : Net X E) (x : X) :
    occupied g * bit x true * occupied g = lowMode g x * occupied g := by
  let D := mode x (filled (hopping_adj g))
  let R := mode x (emptyBand (hopping_adj g))
  have hd : D * occupied g = 0 := negative_block g x _ (by intro r hr; simp [hr.not_gt])
  have hr : Rᴴ * occupied g = 0 := positive_block g x _ (by intro r hr; simp [hr.not_gt])
  have hh : occupied g * R = 0 := by
    simpa only [conjTranspose_mul,(occupied_cut g).adj.eq,conjTranspose_conjTranspose,
      conjTranspose_zero] using congrArg Matrix.conjTranspose hr
  have hv : bit x true = D + lowMode g x + R := by
    unfold D R lowMode zeroBand
    simpa only [map_add,mode_one] using (congrArg (mode x) (three_bands (hopping_adj g))).symm
  rw [hv,Matrix.mul_add,hh,add_zero,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc,hd,
    Matrix.mul_zero,zero_add,(lowMode_comm g x).eq,Matrix.mul_assoc,(occupied_cut g).square]

theorem compress_hole (g : Net X E) (x : X) :
    occupied g * bit x false * occupied g = (lowMode g x)ᴴ * occupied g := by
  simpa only [conjTranspose_mul,(occupied_cut g).adj.eq,bit_adj,Bool.not_true,
    (low_adj_comm g x).eq,Matrix.mul_assoc] using congrArg Matrix.conjTranspose (compress_bit g x)

end Fermi

end Exciton
