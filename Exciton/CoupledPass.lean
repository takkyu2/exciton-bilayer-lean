module

public import Exciton.CoupledTransit

/-! Algebra of trace estimates uniform over the inserted matrix. -/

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

theorem Passes.mono (hp : 0 < (exp H).trace.re) (h : Passes H A a) (he : a ≤ b) :
    Passes H A b := by
  intro B
  exact (h B).trans (by gcongr)

theorem passes_exact (_hp : 0 < (exp H).trace.re) (he : Commute (exp H) A) :
    Passes H A 0 := by
  intro B
  rw [← Matrix.mul_assoc,he.eq,Matrix.mul_assoc,trace_mul_comm A,Matrix.mul_assoc]
  simp

theorem Passes.add (h : Passes H A a) (k : Passes H B b) : Passes H (A+B) (a+b) := by
  intro D
  simp only [Matrix.add_mul,Matrix.mul_add,trace_add]
  rw [add_sub_add_comm,mul_add,mul_add]
  exact (norm_add_le ..).trans (add_le_add (h D) (k D))

theorem Passes.approx (hh : H.IsHermitian) (hp : 0 < (exp H).trace.re) (h : Passes H A a)
    (he : rms H (B-A) ≤ b) (hc : rms H (B-A)ᴴ ≤ b) : Passes H B (a+2*b) := by
  have hk : Passes H (B-A) (2*b) := by
    intro D
    apply (norm_sub_le ..).trans
    apply (add_le_add (tail_left hh hp _ _) (tail_right hh hp _ _)).trans
    rw [two_mul,mul_add,mul_add]
    gcongr
  simpa only [add_sub_cancel] using h.add hk

theorem Passes.mul (hp : 0 < (exp H).trace.re) (h : Passes H A a) (k : Passes H B b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : ‖A‖ ≤ r) (hc : ‖B‖ ≤ c) :
    Passes H (A*B) (c*a+r*b) := by
  intro D
  have h₁ := h (B*D)
  have h₂ := k (D*A)
  simp only [Matrix.mul_assoc] at h₁ h₂ ⊢
  apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ (exp H * (B*(D*A))).trace _)
  apply (add_le_add h₁ h₂).trans
  rw [mul_add,mul_add]
  apply add_le_add
  · rw [← mul_assoc ‖D‖,mul_comm ‖D‖]
    gcongr
    exact (norm_mul_le ..).trans (by gcongr)
  rw [← mul_assoc ‖D‖]
  gcongr
  exact (norm_mul_le ..).trans (by gcongr)

end Coupled

end Exciton
