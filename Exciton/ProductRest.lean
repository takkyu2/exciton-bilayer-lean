module

public import Exciton.CurrentIdentity

/-! Combining two autonomous components without imposing equality of particle numbers in intermediate states. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J X : Type} [Fintype I] [Fintype J] [Fintype X]
  {K N : Mat I} {L M : Mat J} {D : X → Mat I} {F : X → Mat J}
  {A B T : Matrix I J ℂ} {U : ℝ}

variable [DecidableEq I] [DecidableEq J]
variable {Y : Type} [Fintype Y] {G : Y → Mat J}


def tandem (K : Mat I) (L : Mat J) := K ⊗ₖ 1 + 1 ⊗ₖ L

def together (D : X → Mat I) (F : Y → Mat J) : X ⊕ Y → Mat (I × J) :=
  Sum.elim (fun x => D x ⊗ₖ 1) (fun y => 1 ⊗ₖ F y)

omit [DecidableEq I] in
theorem Rest.conserves (hn : Rest K D U N) :
    K*N + N*Kᴴ = U • (∑ x, D x*N*(D x)ᴴ) :=
  sub_eq_zero.mp hn.equilibrium

theorem Rest.tensor (hn : Rest K D U N) (hm : Rest L G U M) :
    Rest (tandem K L) (together D G) U (N ⊗ₖ M) := by
  refine ⟨?_,?_,hn.positive.kronecker hm.positive,?_⟩
  · simp [tandem,IsHermitian,conjTranspose_kronecker,hn.drift.eq,hm.drift.eq]
  · rintro (x|y)
    · simp [together,IsHermitian,conjTranspose_kronecker,(hn.probes x).eq]
    simp [together,IsHermitian,conjTranspose_kronecker,(hm.probes y).eq]
  rw [loss_apply,sub_eq_zero,tandem,Fintype.sum_sum_type]
  simp only [together,Sum.elim_inl,Sum.elim_inr,conjTranspose_add,conjTranspose_kronecker,
    conjTranspose_one,Matrix.add_mul,Matrix.mul_add,← mul_kronecker_mul,Matrix.mul_one,
    Matrix.one_mul,smul_add]
  rw [← kron_sum_left,← kron_sum_right,← smul_kronecker,← kronecker_smul,← hn.conserves,
    ← hm.conserves,add_kronecker,kronecker_add]
  abel

omit [Fintype Y] in
theorem distinguishes_left {I' J' : Type} [Fintype I'] [Fintype J'] [DecidableEq I']
    [DecidableEq J'] {D' : X → Mat I'} {G' : Y → Mat J'} {a b : ℂ}
    (h : ∑ x, D x = a • 1) (h' : ∑ x, D' x = b • 1) (hn : a ≠ b) :
    Distinguishes (together D G) (together D' G') := by
  intro A hx
  have ht : (∑ x, D x ⊗ₖ (1:Mat J)) * A = A * (∑ x, D' x ⊗ₖ (1:Mat J')) := by
    rw [Matrix.sum_mul,Matrix.mul_sum]
    exact sum_congr rfl fun x _ => sub_eq_zero.mp (hx (.inl x))
  rw [← kron_sum_left,← kron_sum_left,h,h',smul_kronecker,smul_kronecker,one_kronecker_one,
    one_kronecker_one,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one] at ht
  exact (smul_eq_zero.mp (by rw [sub_smul,ht,sub_self] : (a-b) • A = 0)).resolve_left
    (sub_ne_zero.mpr hn)


end Virtual

end Exciton
