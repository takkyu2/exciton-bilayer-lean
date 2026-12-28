module

public import Exciton.CoupledAccurate

/-! Scaling the physical bond and the field with the thermal parameter βh²/U. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Coupled

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {n m : ℕ} {t s b c u : ℝ} {z : ℂ}

open Thermal Defect
variable {v g : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]
  {A B D H P Q V : Mat I} {r a : ℝ}

variable {κ ε : ℝ}
open Fermi

open Filter Topology
variable {c₀ c₁ d : ℝ}
variable {U J H₀ H₁ b₀ b₁ F S : ℝ}

def scaledRate (n : ℕ) (U J : ℝ) := U*J*(n:ℝ)^2/2
def strength (b U J : ℝ) := b*U*J
def center (b U J F : ℝ) := (b*F)/(2*strength b U J)

structure Central (n : ℕ) (U J S : ℝ) : Prop where
  width : 1 ≤ (n:ℝ)
  period : 0 < S
  low : S*n/2704 ≤ scaledRate n U J
  high : scaledRate n U J ≤ 16*S*n

structure Range (S b₀ b₁ H₀ H₁ b F : ℝ) : Prop where
  cold : 0 < b₀
  low : b₀ ≤ b
  high : b ≤ b₁
  tilt : 0 < H₀
  lower : H₀ ≤ F
  upper : F ≤ H₁
  small : 1352*H₁ ≤ S

namespace Central
variable (h : Central n U J S) (k : Range S b₀ b₁ H₀ H₁ b F)
include h

theorem rate : S/1352 ≤ U*J*n ∧ U*J*n ≤ 32*S := by
  have he := h.low
  have hh := h.high
  have hn := zero_lt_one.trans_le h.width
  unfold scaledRate at he hh
  constructor
  · apply le_of_mul_le_mul_right _ hn
    linarith
  apply le_of_mul_le_mul_right _ hn
  linarith

include k

theorem window : Window n (center b U J F) (strength b U J)
    (b₀*S/1352) (32*b₁*S) (H₀/(64*S)) := by
  have hs := h.period
  have ht := k.tilt
  have hb := k.cold
  have hb' := k.cold.trans_le k.low
  have hn := zero_lt_one.trans_le h.width
  have hj := (show 0 < S/1352 by positivity).trans_le h.rate.1
  have hp := pos_of_mul_pos_left hj hn.le
  have hg : 0 < strength b U J := by rw [strength,mul_assoc]; positivity
  refine ⟨h.width,by positivity,?_,?_,by positivity,?_,?_⟩
  · unfold strength
    linarith [mul_le_mul k.low h.rate.1 (by positivity) hb'.le]
  · unfold strength
    linarith [mul_le_mul k.high h.rate.2 hj.le (hb'.le.trans k.high)]
  · rw [center,le_div_iff₀ (by positivity),div_mul_eq_mul_div,div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    unfold strength
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul k.lower h.rate.2 hj.le
      (ht.le.trans k.lower)) hb'.le]
  rw [center,← mul_div_assoc,div_le_iff₀ (by positivity)]
  unfold strength
  linarith [mul_le_mul_of_nonneg_left (show F ≤ U*J*n by linarith [k.upper,k.small,h.rate.1])
      hb'.le]

end Central

end Coupled

end Exciton
