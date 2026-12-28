module

public import Exciton.AvensPrice

/-! Logarithms of an exact positive sum respect a common oscillation bound. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
variable {K ρ : ι → ℝ} {ε : ℝ} {L : ℕ} {W : (Point N → ℝ) → ℝ}

open Trails Knots
variable {m a c : ℝ} {H B : (Point N → ℝ) → ℝ}
    {D : Point N → Point N → (Point N → ℝ) → ℝ}


theorem BranchWeights.log_control (h : BranchWeights a ε H B) (ha : 0 < a)
    (he : ε ≤ 1/2) (t : Point N → ℝ) :
    |Real.log (B t) - Real.log a - H t| ≤ 2*ε := by
  obtain ⟨h₀,h₁⟩ := h.2.2.2.2 t
  apply near_log h₀ ha he
  have hp := mul_pos ha (Real.exp_pos (H t))
  rw [← div_mul_eq_div_div,div_sub_one hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact h₁

theorem BranchWeights.log_diff (h : BranchWeights a ε H B) (ha : 0 < a)
    (he : ε ≤ 1/2) (hp : 0 ≤ ε) (hd : Fintype.card ι ≤ 3)
    (hs : ∀ t, H (-t) = H t) (t : Point N → ℝ) :
    |Real.log (B t) - Real.log (B 0)| ≤ 4128*ε*circleCost t+4*ε := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h.log_control ha he t)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (h.log_control ha he 0)
  obtain ⟨h₅,h₆⟩ := abs_le.mp (angular_chord h.2.1 hs hd hp t)
  rw [abs_le]
  constructor <;> linarith

theorem log_sum_diff {I : Type} [Fintype I] [Nonempty I] {x y : I → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (he : ∀ i, |Real.log (x i) - Real.log (y i)| ≤ a) :
    |Real.log (∑ i, x i) - Real.log (∑ i, y i)| ≤ a := by
  have up (u v : I → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
      (hh : ∀ i, Real.log (u i) - Real.log (v i) ≤ a) :
      Real.log (∑ i, u i) ≤ a + Real.log (∑ i, v i) := by
    have h₁ : 0 < ∑ i, u i := sum_pos (fun i _ => hu i) univ_nonempty
    have h₂ : 0 < ∑ i, v i := sum_pos (fun i _ => hv i) univ_nonempty
    rw [← Real.exp_le_exp,Real.exp_log h₁,Real.exp_add,Real.exp_log h₂,mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp (hh i))
    rwa [Real.exp_add,Real.exp_log (hu i),Real.exp_log (hv i)] at h
  have h₁ := up x y hx hy (fun i => (abs_le.mp (he i)).2)
  have h₂ := up y x hy hx (fun i => by linarith [(abs_le.mp (he i)).1])
  rw [abs_le]
  constructor <;> linarith


end Torus

end Exciton
