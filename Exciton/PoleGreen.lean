module

public import Exciton.SeaSectors

/-! A lower bound on the charged subspace controls the resolvent of a single transferred particle. -/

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

variable {W D T S R Y V F : Mat I} {c r ε : ℝ}


theorem protected_null (h : A.IsHermitian) (hp : Cut P) (hb : 0 < b) (hg : b • P ≤ A) :
    P * nullProj h = 0 := by
  have he := cut_mono (null_cut h) hg
  have hh : nullProj h * A = 0 := by rw [nullProj,Matrix.sub_mul,Matrix.one_mul,green_eq,sub_self]
  rw [hh,Matrix.zero_mul,Matrix.mul_smul,Matrix.smul_mul] at he
  have hx : 0 ≤ nullProj h * P * nullProj h := by
    simpa only [Matrix.mul_zero,Matrix.zero_mul] using cut_mono (null_cut h) hp.ge
  have ht := (smul_eq_zero.mp (le_antisymm he (smul_nonneg hb.le hx))).resolve_left hb.ne'
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  rw [conjTranspose_mul,(null_cut h).adj.eq,hp.adj.eq,Matrix.mul_assoc,← Matrix.mul_assoc P P,
    hp.square,← Matrix.mul_assoc,ht]

theorem protected_inverse (h : A.IsHermitian) (hp : Cut P) (hb : 0 < b) (hg : b • P ≤ A)
    (hv : P * V = V) : A * (green h * V) = V := by
  have hh : nullProj h * P = 0 := by
    simpa only [conjTranspose_mul,(null_cut h).adj.eq,hp.adj.eq,conjTranspose_zero] using
      congrArg Matrix.conjTranspose (protected_null h hp hb hg)
  have hc : Commute (green h) A := diagFun_commutes h (·⁻¹) (Commute.refl A)
  rw [nullProj,Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at hh
  calc
    _ = green h * A * (P * V) := by rw [hv,hc.eq,Matrix.mul_assoc]
    _ = _ := by rw [← Matrix.mul_assoc,← hh,hv]

theorem protected_norm (hp : P * Y = Y) (hg : b • P ≤ A) (hb : 0 < b) :
    b*‖Y‖ ≤ ‖A*Y‖ := by
  have ht := (Matrix.le_iff.mp hg).conjTranspose_mul_mul_same Y
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_assoc,hp] at ht
  have he := CStarAlgebra.norm_le_norm_of_le_of_nonneg (Matrix.le_iff.mpr ht)
    (smul_nonneg hb.le (posSemidef_conjTranspose_mul_self Y).nonneg)
  have hh := he.trans (norm_mul_le ..)
  rw [norm_smul,Real.norm_of_nonneg hb.le,l2_opNorm_conjTranspose_mul_self,
    l2_opNorm_conjTranspose] at hh
  by_cases hz : ‖Y‖ = 0
  · rw [hz,mul_zero]; exact norm_nonneg _
  apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
  nlinarith

end Fermi

end Exciton
