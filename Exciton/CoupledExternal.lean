module

public import Exciton.CoupledUnits

/-! Bounds on the physical transverse amplitude and on the coefficient of the external cosine. -/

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

def coupling (b U J κ : ℝ) := 2*b*U*J / κ^2

namespace Zone
variable (h : Zone n v g κ)
include h

theorem norm_width : 1 ≤ κ*n ∧ κ*n ≤ 4 := by
  have hn : 1 ≤ (n:ℝ) := by
    have hp : 0 < (n:ℝ) := h.tilt.trans_le h.cap
    exact_mod_cast (show 1 ≤ n from (show 0 < n by exact_mod_cast hp))
  have hk := h.scale
  have he : 2 ≤ κ*(n+1:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [h.transverse,sq_nonneg (κ*v)]
  constructor <;> nlinarith [h.length]

theorem port_scale (hs : 0 < S)
    (hl : 1/(10*S) ≤ a*n) (hr : a*n ≤ 12/(5*S)) :
    1/(40*S) ≤ a/κ ∧ a/κ ≤ 12/(5*S) := by
  have he := h.norm_width
  rw [show a/κ = a*n/(κ*n) by
    have hn := h.tilt.trans_le h.cap
    field_simp]
  have hp := zero_lt_one.trans_le he.1
  constructor
  · rw [le_div_iff₀ hp]
    exact (mul_le_mul_of_nonneg_left he.2 (by positivity : 0 ≤ 1/(40*S))).trans
      ((le_of_eq (by ring : 1/(40*S)*4 = 1/(10*S))).trans hl)
  exact (div_le_self (by linarith [show 0 < 1/(10*S) by positivity]) he.1).trans hr

theorem external_scale (hb : 0 < b) (hs : 0 < S)
    (hl : 1/(256*S) ≤ scaledRate n U J) (hr : scaledRate n U J ≤ 256/S) :
    b/(1024*S) ≤ coupling b U J κ ∧ coupling b U J κ ≤ 1024*b/S := by
  have hn := h.tilt.trans_le h.cap
  have hk := h.scale
  have he := h.norm_width
  have hp := zero_lt_one.trans_le he.1
  rw [show coupling b U J κ = 4*b*scaledRate n U J / (κ*n)^2 by
    unfold coupling scaledRate
    field_simp
    ring]
  have ht := (show 0 < 1/(256*S) by positivity).trans_le hl
  constructor
  · rw [le_div_iff₀ (by positivity)]
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le he.2 2) (by positivity))
    apply le_trans _ (mul_le_mul_of_nonneg_left hl (show 0 ≤ 4*b by positivity))
    exact le_of_eq (by ring)
  apply le_trans (div_le_self (by positivity) (one_le_pow₀ he.1))
  exact (mul_le_mul_of_nonneg_left hr (show 0 ≤ 4*b by positivity)).trans_eq (by ring)

end Zone

end Coupled

end Exciton
