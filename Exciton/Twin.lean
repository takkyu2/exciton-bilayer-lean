module

public import Exciton.SectorMean

/-! A two-matrix Peierls inequality from a single Hermitian dilation. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Thermal

open Embed Weak Virtual Circuit
open scoped ComplexOrder ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B C D P Q S : Mat I} {W : Matrix I J ℂ} {a b c d t : ℝ}

variable {P' B' D' : Mat J} {γ δ : ℝ}
open scoped MatrixOrder
variable {G F H R : Mat I} {x y z : ℝ}
open Cold Defect
variable {M N : Mat I} {c u v : ℝ}

variable {U V : Matrix J I ℂ}

theorem push_mass (hu : Uᴴ*U=1) (ha : Through U D' B) (M : Mat I) :
    massOf (U*M*Uᴴ) D' = massOf M B := by
  rw [massOf,massOf,← Matrix.mul_assoc,← Matrix.mul_assoc,ha.exp,Matrix.trace_mul_comm,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul]

theorem twin_shift (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hu : Uᴴ*U=1) (hv : Vᴴ*V=1) (hz : Uᴴ*V=0)
    (hp : Cut P) (hc : Commute A P) (x : ℝ) :
    (1+x) * massOf P A + mean A P (B-A) ≤ Real.exp x * massOf P B := by
  let Y := U*A*Uᴴ + V*B*Vᴴ
  have hy : Y.IsHermitian := by
    simp only [Y,IsHermitian,conjTranspose_add,conjTranspose_mul,
      conjTranspose_conjTranspose,ha.eq,hb.eq,Matrix.mul_assoc]
  have he : Vᴴ*U=0 := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero]
      using congrArg Matrix.conjTranspose hz
  have hf : Through U Y A := by
    rw [Through,show Y = U*A*Uᴴ + V*B*Vᴴ from rfl,Matrix.add_mul,Matrix.mul_assoc _ Uᴴ,
      Matrix.mul_assoc _ Vᴴ,hu,he,Matrix.mul_one,Matrix.mul_zero,add_zero]
  have hg : Through V Y B := by
    rw [Through,show Y = U*A*Uᴴ + V*B*Vᴴ from rfl,Matrix.add_mul,Matrix.mul_assoc _ Uᴴ,
      Matrix.mul_assoc _ Vᴴ,hz,hv,Matrix.mul_one,Matrix.mul_zero,zero_add]
  have ht : Uᴴ*Y=A*Uᴴ := by
    simpa only [conjTranspose_mul,hy.eq,ha.eq] using congrArg Matrix.conjTranspose hf
  have hh := thermal_tangent hy (V*P*Uᴴ) x
  have hq : Y*(V*P*Uᴴ) - V*P*Uᴴ*Y = V*(B-A)*P*Uᴴ := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hg,Matrix.mul_assoc _ Uᴴ,ht,
      ← Matrix.mul_assoc (V*P),Matrix.mul_assoc V P,hc.symm.eq,Matrix.mul_sub,
      Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_assoc V A]
  rw [hq,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hp.adj.eq] at hh
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ V,← Matrix.mul_assoc Uᴴ U,
    hu,hv,Matrix.one_mul,← Matrix.mul_assoc P P,hp.square] at hh
  have hu' := push_mass hu hf (P*(B-A)*P)
  have hp' := push_mass hu hf P
  have hv' := push_mass hv hg P
  simp only [Matrix.mul_assoc] at hu' hp' hv'
  rw [hp',hu',hv',← Matrix.mul_assoc P] at hh
  exact hh

end Thermal

end Exciton
