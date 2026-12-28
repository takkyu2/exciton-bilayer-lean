module

public import Exciton.HeatHigh

/-! One excursion across the gap costs its reciprocal also for the low initial block. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
    {A B C P Q R S : Mat I} {D : Mat J} {W : Matrix I J ℂ} {G : Mat K}
    {Y : Matrix K L ℂ} {γ ρ : ℝ}

open scoped MatrixOrder
open intervalIntegral
variable {a b c t : ℝ}

variable {H : Mat I}

theorem Separated.inside (hs : Separated H P Q a) (hb : ‖B‖ ≤ b) :
    ‖P * B * P‖ ≤ b := by
  have hp := project_bound hs.proj hs.herm
  exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hp).trans
    ((norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hp).trans hb)))

theorem Separated.back [Nonempty I] (hs : Separated H P Q a) (hb : ‖B‖ ≤ b) :
    ‖exp (H+B) * P - P * exp (P*B*P)‖ ≤
      ((1/a) + (Real.exp b * b) * (1/a)) * b * Real.exp b := by
  have hb' := (norm_nonneg _).trans hb
  let d := Real.exp b * b * (1/a)
  let f := fun s : ℝ => (Real.exp (s * -a) + d) * b * Real.exp b
  have he (s : ℝ) (h : s ∈ Set.Icc (0:ℝ) 1) :
      ‖blend (H+B) ((H+B)*P-P*(P*B*P)) (P*B*P) 1 s‖ ≤ f s := by
    have h1 := hs.leakage hb h
    have h2 : ‖B * P‖ ≤ b := (norm_mul_le ..).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (project_bound hs.proj hs.herm)).trans hb)
    have h3 := (Growth.norm (hs.inside hb)).segment (t:=1-s)
      ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩ hb'
    rw [blend,hs.p_left,Matrix.mul_assoc Q,← Matrix.mul_assoc _ Q]
    have hd : 0 ≤ d := by unfold d; have := hs.pos; positivity
    exact (norm_mul_le ..).trans (mul_le_mul
      ((norm_mul_le ..).trans (mul_le_mul h1 h2 (norm_nonneg _) (by have := hs.pos; positivity)))
      h3 (norm_nonneg _) (by change 0 ≤ (Real.exp _ + d) * b; positivity))
  have hh := blend_bound (H+B) P (P*B*P) zero_le_one (by unfold f; fun_prop : Continuous f) he
  rw [one_smul,one_smul] at hh
  refine hh.trans ?_
  unfold f
  rw [integral_mul_const,integral_mul_const,
    integral_add ((by fun_prop : Continuous (fun s : ℝ => Real.exp (s * -a))).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),integral_const,sub_zero,one_smul]
  gcongr
  exact left_area hs.pos 1


end Virtual

end Exciton
