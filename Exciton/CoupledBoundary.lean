module

public import Exciton.CoupledEdgeTrace

/-! Two boundary estimates that allow an arbitrary bounded test matrix on the time slice. -/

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

theorem tail_right (h : H.IsHermitian) (hp : 0 < (exp H).trace.re) (A B : Mat I) :
    ‖(exp H * (B*A)).trace‖ ≤ (exp H).trace.re * (‖B‖ * rms H A) :=
  (rms_trace h hp _).trans (mul_le_mul_of_nonneg_left (rms_mul h le_rfl _) hp.le)

theorem tail_left (h : H.IsHermitian) (hp : 0 < (exp H).trace.re) (A B : Mat I) :
    ‖(exp H * (A*B)).trace‖ ≤ (exp H).trace.re * (‖B‖ * rms H Aᴴ) := by
  have he := tail_right h hp Aᴴ Bᴴ
  rwa [← conjTranspose_mul,trace_conj h,Complex.norm_conj,l2_opNorm_conjTranspose] at he

theorem adj_turn (h : H.IsHermitian) (A : Mat I) (t : ℝ) :
    (turn H A t)ᴴ = turn H Aᴴ t := by
  simp [turn,evol,← Matrix.exp_conjTranspose,h.eq,Matrix.mul_assoc]

def twoPart (H A B : Mat I) (z : ℂ) :=
  (evol H (1-z) * A * evol H z * B).trace

theorem twoPart_boundary (h : H.IsHermitian) (hp : 0 < (exp H).trace.re)
    (ha : rms H A ≤ a) (hc : rms H Aᴴ ≤ a)
    (B : Mat I) (hz : z.re = 0 ∨ z.re = 1) :
    ‖twoPart H A B z‖ ≤ (exp H).trace.re * (‖B‖ * a) := by
  have he : turn H A (-z.im) =
      evol H (-(z.im*Complex.I)) * A * evol H (z.im*Complex.I) := by simp [turn]
  rcases hz with hz|hz
  · have heq : z = z.im*Complex.I := by simpa [hz] using (Complex.re_add_im z).symm
    have hh := tail_left h hp (turn H A (-z.im)) B
    rw [adj_turn h] at hh
    have hk : twoPart H A B z = (exp H * (turn H A (-z.im) * B)).trace := by
      rw [twoPart,he,heq,sub_eq_add_neg,evol_add,evol_one]
      simp [Matrix.mul_assoc]
    rw [hk]
    exact hh.trans (by gcongr; exact (turn_le h _ _).trans hc)
  have heq : z = z.im*Complex.I + 1 := by simpa [hz,add_comm] using (Complex.re_add_im z).symm
  have hk : twoPart H A B z = (exp H * (B * turn H A (-z.im))).trace := by
    rw [twoPart,he,heq,show 1-(z.im*Complex.I+1) = -(z.im*Complex.I) by ring,evol_add,
      evol_one,← Matrix.mul_assoc _ (evol H (z.im*Complex.I)),Matrix.mul_assoc _ (exp H),trace_mul_comm]
    simp [Matrix.mul_assoc]
  rw [hk]
  exact (tail_right h hp _ B).trans (by gcongr; exact (turn_le h _ _).trans ha)

end Coupled

end Exciton
