module

public import Exciton.CoupledChemical

/-! Scalar shifts multiply every time-ordered trace by the same exponential. -/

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

variable {ι : Type} [Fintype ι] {τ σ y : ι → ℝ} {F : (ι → ℂ) → ℂ}

variable [DecidableEq ι] {l : List ι} {x : ι → Letter}

theorem evol_shift (H : Mat I) (a z : ℂ) :
    evol (a • 1 + H) z = Complex.exp (z*a) • evol H z := by
  rw [evol,evol,smul_add,smul_smul,Matrix.exp_add_of_commute _ _
    ((Commute.one_left _).smul_left _),Ribbon.exp_scalar,Matrix.smul_mul,Matrix.one_mul]

omit [DecidableEq ι] [Fintype ι] in
theorem row_shift (H : Mat I) (a : ℂ) (L : ι → Mat I) (l : List ι) (u : ι → ℂ) :
    row (a • 1 + H) L u l = Complex.exp ((l.map u).sum*a) • row H L u l := by
  induction l with
  | nil => simp [row]
  | cons i l ih =>
    rw [row_cons,row_cons,ih,evol_shift,Matrix.mul_smul (L i),Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,List.map_cons,List.sum_cons,add_mul,Complex.exp_add]

theorem whole_shift (hl : Whole l) (ht : Times τ) (H : Mat I) (a : ℂ) (L : ι → Mat I) :
    row (a • 1 + H) L (fun i => (τ i:ℂ)) l =
      Complex.exp a • row H L (fun i => (τ i:ℂ)) l := by
  rw [row_shift,hl.sum,← Complex.ofReal_sum,ht.total,Complex.ofReal_one,one_mul]

theorem heat_shift (H : Mat I) (a : ℂ) : exp (a • 1 + H) = Complex.exp a • exp H := by
  simpa only [evol_one,one_mul] using evol_shift H a 1

def AccurateAt (H : Mat (Pair n)) (v κ ε : ℝ) :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (l : List ι), Whole l →
  ∀ (x : ι → Letter) (τ : ι → ℝ), Times τ →
  ∀ (K : Mat (Pair n)), Commute (mag n) K → ∀ z : ℂ, |z.im| ≤ 1 →
  ‖(K * rotor n κ z * row H (fun i => (x i).value n κ) (fun i => (τ i:ℂ)) l).trace -
     phase z (degreeOf x) * (gainOf v κ x • (exp H * K).trace)‖ ≤
    ‖(exp H).trace‖ * (‖K‖ * (6144^(Fintype.card ι) * ε))

theorem Accurate.shift (h : Accurate n v g ε) (he : 0 ≤ ε) (a : ℂ) :
    AccurateAt (a • 1 + gas n v g) v (factor n v) ε := by
  intro ι _ _ l hl x τ ht K hk z hz
  have hh := h ι l hl x τ ht K hk z hz
  rw [whole_shift hl ht,Matrix.mul_smul,heat_shift,Matrix.smul_mul,trace_smul,trace_smul,
    trace_smul,smul_comm (gainOf ..) (Complex.exp a),mul_smul_comm,← smul_sub,norm_smul,
    norm_smul,mul_assoc ‖Complex.exp a‖]
  exact mul_le_mul_of_nonneg_left (hh.trans
    (mul_le_mul_of_nonneg_right (Complex.re_le_norm (exp (gas n v g)).trace) (by positivity))) (norm_nonneg (Complex.exp a))

end Coupled

end Exciton
