module

public import Exciton.CoupledSelect
public import Exciton.CoupledEcho

/-! Uniform replacement after selecting the compensating harmonic. -/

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

theorem degree_le (hl : Whole l) (x : ι → Letter) :
    (degreeOf x).natAbs ≤ Fintype.card ι := by
  simpa only [order,note,List.map_map,Function.comp_def,hl.sum,List.length_map,hl.size,degreeOf]
    using order_abs (note x 0 l)

namespace Zone
variable (h : Zone n v g κ)
include h

omit [DecidableEq ι] in
theorem gain_le (x : ι → Letter) : |gainOf v κ x| ≤ 2^(Fintype.card ι) := by
  rw [gainOf,Finset.abs_prod]
  exact (prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => h.signal_norm (x i))).trans_eq
    (by rw [prod_const,card_univ])

theorem price_echo (R : Mat (Pair n)) (a : ℝ) (q : ℤ) :
    ‖(exp (gas n v g) * (R * wave n κ (-q) * (a • wave n κ q))).trace -
       a • (exp (gas n v g) * R).trace‖ ≤
       (exp (gas n v g)).trace.re * (‖R‖ * (|a| * (200 * 1024^q.natAbs * jitter n v g κ))) := by
  have hp := h.gas_positive
  have he := (tail_right (gas_adj ..) hp (wave n κ (-q) * wave n κ q - 1) R).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.unison q) (norm_nonneg _)) hp.le)
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_sub,trace_sub] at he
  rw [Matrix.mul_smul,Matrix.mul_smul,trace_smul,← smul_sub,norm_smul,Real.norm_eq_abs,
    Matrix.mul_assoc R]
  exact (mul_le_mul_of_nonneg_left he (abs_nonneg a)).trans_eq (by ring)

theorem price_main (hl : Whole l) (x : ι → Letter) (ht : Times τ) (R : Mat (Pair n)) :
    ‖(R * wave n κ (-degreeOf x) * string n v g κ x l (fun i => (τ i:ℂ))).trace -
      gainOf v κ x • (exp (gas n v g) * R).trace‖ ≤
      (exp (gas n v g)).trace.re * (‖R‖ * (4496 * 2048^(Fintype.card ι) * jitter n v g κ)) := by
  have hp := h.gas_positive
  have he := h.jitter_pos
  have ha := h.marked hl x ht (R * wave n κ (-degreeOf x))
  rw [replacement] at ha
  apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ _ _)
  apply (add_le_add ha (h.price_echo R (gainOf v κ x) (degreeOf x))).trans
  have hw : ‖R * wave n κ (-degreeOf x)‖ ≤ ‖R‖ * 4^(Fintype.card ι) := by
    apply (norm_mul_le ..).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (h.wave_norm _).trans
    rw [Int.natAbs_neg]
    exact pow_le_pow_right₀ (by norm_num) (degree_le hl x)
  apply le_trans (b:=(exp (gas n v g)).trace.re * ((‖R‖ * 4^(Fintype.card ι)) *
      (4296 * 512^(Fintype.card ι) * jitter n v g κ)) +
    (exp (gas n v g)).trace.re * (‖R‖ * (2^(Fintype.card ι) *
      (200 * 1024^(Fintype.card ι) * jitter n v g κ))))
  · gcongr
    · norm_num
    · exact h.gain_le x
    · norm_num
    · exact degree_le hl _
  apply le_of_eq
  rw [show (2048:ℝ) = 4*512 by norm_num,mul_pow,
    show (1024:ℝ) = 2*512 by norm_num,mul_pow,
    show (4:ℝ)^(Fintype.card ι) = 2^(Fintype.card ι)*2^(Fintype.card ι) by rw [← mul_pow]; norm_num]
  ring

end Zone

end Coupled

end Exciton
