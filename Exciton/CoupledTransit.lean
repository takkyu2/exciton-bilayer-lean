module

public import Exciton.CoupledTwoPart

/-! The cost of moving an insertion across a thermal cut is bounded by its thermal commutators. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Coupled

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {n k m : ℕ} {t s b c u : ℝ} {z w : ℂ}

open Thermal Defect
variable {v g : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]
  {A B D H P Q V : Mat I} {r a : ℝ}

variable {κ ε : ℝ}
open Fermi

def transit (H A B : Mat I) (t : ℝ) := (exp ((1-t) • H) * A * exp (t • H) * B).trace

theorem transit_velocity (H A B : Mat I) (t : ℝ) :
    HasDerivAt (transit H A B) (-twoPart H (bracket H A) B t) t := by
  have hh := ((((hasDerivAt_exp_smul_const H (1-t)).scomp t
    ((hasDerivAt_id' t).const_sub 1)).mul_const A).fun_mul
      (hasDerivAt_exp_smul_const' H t)).mul_const B
  have he : HasDerivAt (transit H A B) (exp ((1-t) • H) * (A*H-H*A) * exp (t • H) * B).trace t := by
    apply (traceLinearMap I ℝ ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    convert hh using 1 <;> try rfl
    let R := exp ((1-t) • H)
    let S := exp (t • H)
    change R*(A*H-H*A)*S*B = ((-1:ℝ) • (R*H) * A * S + R*A*(H*S))*B
    simp only [neg_smul,one_smul,neg_mul,Matrix.add_mul,
      Matrix.mul_assoc,Matrix.mul_add,mul_neg,sub_eq_neg_add]
  apply he.congr_deriv
  simp only [twoPart,evol,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.coe_smul,
    bracket_def]
  rw [← trace_neg,← Matrix.neg_mul,← Matrix.neg_mul,← Matrix.mul_neg,neg_sub]

def Passes (H A : Mat I) (e : ℝ) : Prop :=
  ∀ B : Mat I, ‖(exp H * (A*B)).trace - (exp H * (B*A)).trace‖ ≤
    (exp H).trace.re * (‖B‖ * e)

theorem passes_by_deriv [Nonempty I] (h : H.IsHermitian) (hp : 0 < (exp H).trace.re)
    (ha : rms H (bracket H A) ≤ a) (hc : rms H (bracket H A)ᴴ ≤ a) :
    Passes H A (6*a) := by
  intro B
  have he (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      ‖deriv (transit H A B) t‖ ≤ 6 * ((exp H).trace.re * (‖B‖ * a)) := by
    rw [(transit_velocity H A B t).deriv,norm_neg]
    exact twoPart_le h hp ha hc _ ht
  have hh := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (transit_velocity H A B t).differentiableAt) he
    (Set.right_mem_Icc.mpr zero_le_one) (Set.left_mem_Icc.mpr zero_le_one)
  simp only [transit,sub_zero,sub_self,zero_smul,one_smul,exp_zero,
    Matrix.one_mul,zero_sub,norm_neg,norm_one,mul_one,Matrix.mul_assoc] at hh
  rw [trace_mul_comm A (exp H * B),Matrix.mul_assoc] at hh
  exact hh.trans_eq (by ring)

end Coupled

end Exciton
