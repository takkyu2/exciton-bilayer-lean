module

public import Exciton.Vertical

/-! Pointwise, absolutely convergent Fourier expansions on each interior line. -/

@[expose] public section
noncomputable section
open Finset Filter Topology Real
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Complex intervalIntegral

variable {f : ℂ → ℂ} {R M x y r : ℝ}
local instance : Fact (0 < turn) := ⟨turn_pos⟩

theorem Band.line_period (hf : Band f R M) (x : ℝ) :
    Function.Periodic (fun t => f (posLine x t)) turn := by
  intro t
  simp only [posLine,ofReal_add,add_mul,← add_assoc,hf.periodic _]

theorem Band.line_cont (hf : Band f R M) (hx : |x| ≤ R) :
    Continuous (fun t => f (posLine x t)) := by
  refine continuous_iff_continuousAt.mpr fun t =>
    (hf.diff (posLine x t) (by simpa using hx)).continuousAt.comp ?_
  unfold posLine
  fun_prop

def Band.loop (hf : Band f R M) (hx : |x| ≤ R) : C(AddCircle turn, ℂ) where
  toFun := (hf.line_period x).lift
  continuous_toFun := by
    apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples turn)).continuous_iff.mpr
    exact hf.line_cont hx

theorem fourier_eval (n : ℤ) (t : ℝ) :
    fourier n (t : AddCircle turn) = cexp (↑n * (↑t * I)) := by
  rw [fourier_coe_apply,turn,Complex.ofReal_mul,Complex.ofReal_ofNat]
  congr 1
  field_simp [Real.pi_ne_zero]

theorem Band.coeff (hf : Band f R M) (hx : |x| ≤ R) :
    fourierCoeff (hf.loop hx) = cyl f x := by
  funext n
  rw [fourierCoeff_eq_intervalIntegral _ _ 0,cyl,zero_add]
  simp only [fourier_eval,Int.cast_neg,smul_eq_mul]
  rfl

theorem exp_smaller (h : r + 1 ≤ R) : Real.exp (r-R) ≤ 1/2 := by
  rw [← neg_sub,Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  have he := Real.add_one_le_exp (R-r)
  linarith

def term (f : ℂ → ℂ) (x t : ℝ) (n : ℤ) := cyl f x n * cexp (↑n * (↑t * I))

theorem term_norm (f : ℂ → ℂ) (x t : ℝ) (n : ℤ) : ‖term f x t n‖ = ‖cyl f x n‖ := by
  rw [term,norm_mul,Complex.norm_exp]
  simp

theorem Band.fourier_sum (hf : Band f R M) (hx : |x| ≤ r) (hr : r+1 ≤ R) (t : ℝ) :
    HasSum (term f x t) (f (posLine x t)) := by
  have hl : r ≤ R := by linarith
  have hg := ((hasSum_geometric_of_lt_one (Real.exp_pos _).le
    ((exp_smaller hr).trans_lt (by norm_num))).mul_left M).summable
  have hs : Summable (cyl f x) :=
    .of_nat_of_neg (.of_norm_bounded hg fun n => (hf.geometric hx hl n).1)
      (.of_norm_bounded hg fun n => (hf.geometric hx hl n).2)
  have hc := hf.coeff (hx.trans hl)
  rw [← hc] at hs
  have hsum := has_pointwise_sum_fourier_series_of_summable hs (t : AddCircle turn)
  simp only [hc,fourier_eval,smul_eq_mul] at hsum
  exact hsum

end Exciton.Cold
