module

public import Exciton.SeaSlice

/-! Spectral splitting at the particle-hole symmetric energy. -/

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


def filled (h : A.IsHermitian) := pick h (fun u => if u < 0 then 1 else 0)
def emptyBand (h : A.IsHermitian) := pick h (fun u => if 0 < u then 1 else 0)

theorem null_on (h : A.IsHermitian) (he : A * B = a • B) :
    nullProj h * B = (if a = 0 then B else 0) := by
  split
  · next hz =>
    rw [nullProj,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,he,hz,zero_smul,
      Matrix.mul_zero,sub_zero]
  next hz =>
    have ht : nullProj h * A = 0 := by
      rw [nullProj,Matrix.sub_mul,Matrix.one_mul,green_eq,sub_self]
    have hw : a • (nullProj h * B) = 0 := by
      rw [← Matrix.mul_smul,← he,← Matrix.mul_assoc,ht,Matrix.zero_mul]
    exact (smul_eq_zero.mp hw).resolve_left hz

theorem three_bands (h : A.IsHermitian) : filled h + nullProj h + emptyBand h = 1 := by
  apply on_slices h
  intro i
  rw [Matrix.add_mul,Matrix.add_mul,filled,emptyBand,pick_on h (slice_left _ _),
    pick_on h (slice_left _ _),null_on h (slice_left _ _),Matrix.one_mul]
  rcases lt_trichotomy (h.eigenvalues i) 0 with hn|hn|hn
  · simp [hn,hn.ne,hn.not_gt]
  · simp [hn]
  simp [hn,hn.ne',hn.not_gt]

theorem opposite_bands (h : A.IsHermitian) (hs : A * B = -(B * A)) :
    filled h * B = B * emptyBand h := by
  apply on_slices h
  intro i
  have he : A * (B * slice h i) = -h.eigenvalues i • (B * slice h i) := by
    rw [← Matrix.mul_assoc,hs,Matrix.neg_mul,Matrix.mul_assoc,slice_left,Matrix.mul_smul,neg_smul]
  rw [Matrix.mul_assoc,Matrix.mul_assoc,filled,emptyBand,pick_on h he,
    pick_on h (slice_left _ _),Matrix.mul_smul]
  simp only [neg_lt_zero]

end Fermi

end Exciton
