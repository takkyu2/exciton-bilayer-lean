module

public import Exciton.SeaLocal
public import Exciton.SeaAction

/-! Compress one local density exactly on the entire, possibly degenerate, free ground space. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Fermi

open Cold Weak Magnet Virtual Circuit Spread
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {X I J E : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype E] {g : Net X E} {L : Finset X}
    {x y z : X} {U t b γ a : ℝ} {A B C P : Mat I} {K M N : Mat (Finset X)} {H : Mat (Fock X)}


variable {S D R : Mat I}

theorem compress_field (hp : Cut P) (hd : D*P = 0) (hr : Rᴴ*P = 0) (hc : Commute P C)
    (hv : S = D+C+R) (ha : Dᴴ*S + S*Dᴴ = a • (1 : Mat I)) :
    P * (S*Sᴴ) * P = (a • (1 : Mat I) + C*Cᴴ) * P := by
  have hd' : P*Dᴴ = 0 := by
    simpa only [conjTranspose_mul,hp.adj.eq,conjTranspose_zero] using congrArg Matrix.conjTranspose hd
  have hr' : P*R = 0 := by
    simpa only [conjTranspose_mul,hp.adj.eq,conjTranspose_conjTranspose,conjTranspose_zero] using
      congrArg Matrix.conjTranspose hr
  have hc' : Cᴴ*P = P*Cᴴ := by
    simpa only [conjTranspose_mul,hp.adj.eq] using congrArg Matrix.conjTranspose hc.eq
  have he : P*S*P = C*P := by
    rw [hv,Matrix.mul_add,hr',add_zero,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc P D,
      hd,Matrix.mul_zero,zero_add,hc.eq,Matrix.mul_assoc,hp.square]
  have hs : Sᴴ*P = Dᴴ*P + Cᴴ*P := by
    rw [hv,conjTranspose_add,conjTranspose_add,Matrix.add_mul,hr,add_zero,Matrix.add_mul]
  rw [← Matrix.mul_assoc,Matrix.mul_assoc _ Sᴴ,hs,Matrix.mul_add,← Matrix.mul_assoc,
    Matrix.mul_assoc P S Dᴴ,eq_sub_of_add_eq' ha,Matrix.mul_sub,← Matrix.mul_assoc P Dᴴ,
    hd',Matrix.zero_mul,sub_zero,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hp.square,
    hc',← Matrix.mul_assoc,he,Matrix.mul_assoc C,← hc',← Matrix.mul_assoc,
    Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul]

theorem lowMode_comm (g : Net X E) (x : X) : Commute (occupied g) (lowMode g x) := by
  apply sea_comm
  apply sub_eq_zero.mp
  change bracket _ (mode _ _) = _
  rw [kinetic_mode,zeroBand,null_eq,map_zero]

theorem localOcc_comm (g : Net X E) (x : X) : Commute (occupied g) (localOcc g x) := by
  have he := lowMode_comm g x
  apply he.mul_right
  simpa only [Commute,SemiconjBy,conjTranspose_mul,(occupied_cut g).adj.eq] using
    congrArg Matrix.conjTranspose he.eq.symm

def profile (g : Net X E) (x : X) :=
  pedestal g x • (1 : Mat (Finset X)) + localOcc g x

theorem compressed_site (hs : Alternating g L) (x : X) :
    occupied g * singleHop x x * occupied g = profile g x * occupied g := by
  let D := mode x (filled (hopping_adj g))
  let R := mode x (emptyBand (hopping_adj g))
  have hd : D * occupied g = 0 := negative_block g x _ (by intro r hr; simp [hr.not_gt])
  have hr : Rᴴ * occupied g = 0 := positive_block g x _ (by intro r hr; simp [hr.not_gt])
  have hv : bit x true = D + lowMode g x + R := by
    unfold D R lowMode zeroBand
    simpa only [map_add,mode_one] using (congrArg (mode x) (three_bands (hopping_adj g))).symm
  have ha : Dᴴ * bit x true + bit x true * Dᴴ =
      pedestal g x • (1 : Mat (Finset X)) := by
    unfold D
    rw [mode_bit,filled_entry hs]
    simp [Complex.coe_smul]
  simpa only [profile,localOcc,singleHop,bit_adj,Bool.not_true] using
    compress_field (occupied_cut g) hd hr (lowMode_comm g x) hv ha

end Fermi

end Exciton
