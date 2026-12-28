module

public import Exciton.CoupledJump

/-! The angular symbol of an arbitrary ordered word, allowing a complex number tilt at the cut. -/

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
variable {p q : ℤ} {K L : Mat (Pair n)}

theorem norm_phase (θ : ℂ) (q : ℤ) :
    ‖phase θ q‖ = Real.exp (-((q:ℝ)*θ.im)) := by
  simp [phase,Complex.norm_exp,Complex.mul_im]

theorem phase_le (q : ℤ) (hz : |z.im| ≤ 1) : ‖phase z q‖ ≤ 3^q.natAbs := by
  rw [norm_phase]
  apply le_trans (b:=Real.exp q.natAbs)
  · rw [Real.exp_le_exp]
    rw [show (q.natAbs:ℝ) = |(q:ℝ)| by simp]
    apply (neg_le_abs _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hz
  rw [← mul_one (q.natAbs:ℝ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.exp_one_lt_d9]) _

namespace Zone
variable (h : Zone n v g κ)
include h

theorem angular (hl : Whole l) (x : ι → Letter) (ht : Times τ) (hk : Commute (mag n) K)
    (hz : |z.im| ≤ 1) :
    ‖(K * rotor n κ z * string n v g κ x l (fun i => (τ i:ℂ))).trace -
      phase z (degreeOf x) * (gainOf v κ x • (exp (gas n v g) * K).trace)‖ ≤
    (exp (gas n v g)).trace.re * (‖K‖ * (4496 * 6144^(Fintype.card ι) * jitter n v g κ)) := by
  rw [select hl x _ hk z,← mul_sub,norm_mul]
  have hp := h.gas_positive
  have he := h.jitter_pos
  have hh := (phase_le (degreeOf x) hz).trans (pow_le_pow_right₀ (by norm_num) (degree_le hl x))
  apply le_trans (mul_le_mul hh (h.price_main hl x ht K) (norm_nonneg _) (by positivity))
  rw [show (6144:ℝ) = 3*2048 by norm_num,mul_pow]
  exact le_of_eq (by ring)

end Zone

theorem phase_star (z : ℂ) (p : ℤ) : star (phase z p) = phase (conj z) (-p) := by
  simp [phase,← Complex.exp_conj]

theorem in_span (p : ℤ) : -p ∈ spanOf n ↔ p ∈ spanOf n := by
  simp only [spanOf,mem_Icc]
  omega

theorem rotor_adj (n : ℕ) (κ : ℝ) (z : ℂ) :
    (rotor n κ z)ᴴ = rotor n κ (conj z) := by
  rw [rotor,rotor,conjTranspose_sum]
  refine sum_bij' (fun p _ => -p) (fun p _ => -p)
    (fun p hp => (in_span _).mpr hp) (fun p hp => (in_span _).mpr hp)
    (fun p _ => neg_neg p) (fun p _ => neg_neg p) ?_
  intro p _
  rw [conjTranspose_smul,wave_adj,phase_star]

end Coupled

end Exciton
