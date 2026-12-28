module

public import Exciton.LogSpin

/-! The unnormalised thermal functional in a projected sector, including non-Hermitian insertions. -/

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

def mean (A P : Mat I) : Mat I →ₗ[ℝ] ℝ where
  toFun M := massOf (P*M*P) A
  map_add' M N := by
    simp only [massOf,Matrix.mul_add,Matrix.add_mul,trace_add,Complex.add_re]
  map_smul' r M := by
    simp only [massOf,Matrix.mul_smul,Matrix.smul_mul,trace_smul,Complex.smul_re,RingHom.id_apply]

theorem mean_one (A : Mat I) (hp : Cut P) :
    mean A P 1 = massOf P A := by change massOf _ A = _; rw [Matrix.mul_one,hp.square]

theorem mean_symm (ha : A.IsHermitian) (hp : Cut P) (B : Mat I) :
    mean A P (symmPart B) = mean A P B := by
  change massOf (P*symmPart B*P) A = massOf _ _
  rw [← symm_sandwich hp.adj,mass_symm ha]

theorem mean_ge (ha : A.IsHermitian) (hp : Cut P) (hm : 0 ≤ M) : 0 ≤ mean A P M := by
  have ht := (Matrix.nonneg_iff_posSemidef.mp hm).conjTranspose_mul_mul_same P
  rw [hp.adj.eq] at ht
  exact (Magnet.positive_trace (exp_positive ha).posSemidef ht).1

theorem mean_mono (ha : A.IsHermitian) (hp : Cut P) (hm : M ≤ N) :
    mean A P M ≤ mean A P N := by
  have ht := mean_ge ha hp (sub_nonneg.mpr hm)
  rwa [map_sub,sub_nonneg] at ht

theorem mean_guard (ha : A.IsHermitian) (hp : Cut P) (hm : Guard M N) :
    |mean A P M| ≤ mean A P N := by
  have hs := mean_mono ha hp hm.lower
  rw [map_neg,mean_symm ha hp] at hs
  exact abs_le.mpr ⟨hs,(mean_symm ha hp M).symm.le.trans (mean_mono ha hp hm.upper)⟩

theorem shift_guard (ha : A.IsHermitian) (hp : Cut P) (hq : Cut Q)
    (hc : Commute A P) (hr : ‖R‖ ≤ 1) (hs : Q*(R*P) = R*P)
    (hb : Guard (Rᴴ * (A*R - R*A)) B) (x : ℝ) :
    (1+x) * mean A P (Rᴴ * R) ≤ Real.exp x * massOf Q A + mean A P B := by
  have hn : ‖R*P‖ ≤ 1 :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hr).trans hp.norm_le)
  have hh := (thermal_tangent ha (R*P) x).trans
    (mul_le_mul_of_nonneg_left (mass_range ha hq hn hs) (Real.exp_pos x).le)
  have he : A*(R*P) - R*P*A = (A*R - R*A)*P := by
    rw [Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,hc.eq]
  rw [he,conjTranspose_mul,hp.adj.eq] at hh
  have hl := (abs_le.mp (mean_guard ha hp hb)).1
  simp only [mean,LinearMap.coe_mk,AddHom.coe_mk,Matrix.mul_assoc] at hh hl ⊢
  linarith only [hh,hl]

end Thermal

end Exciton
