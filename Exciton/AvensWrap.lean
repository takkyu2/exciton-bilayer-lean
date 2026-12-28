module

public import Exciton.Avens

/-! Quadratic control by the circle energy, including all crossings of the principal cut. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Knots

variable {I : Type} [DecidableEq I] {F : (I → ℝ) → ℝ} {K : I → I → ℝ}

variable [Fintype I] {x y u v a b : I → ℝ} {c d : ℝ} {S : Finset I}

def shortTurn (t : ℝ) := t - round (t / (2*Real.pi)) * (2*Real.pi)

theorem shortTurn_mem (t : ℝ) : |shortTurn t| ≤ Real.pi := by
  have hp := Real.pi_pos
  have hh := mul_le_mul_of_nonneg_right (abs_sub_round (t / (2*Real.pi)))
    (show 0 ≤ 2*Real.pi by positivity)
  rw [← abs_of_pos (show 0 < 2*Real.pi by positivity),← abs_mul,abs_of_pos
    (show 0 < 2*Real.pi by positivity),sub_mul,div_mul_cancel₀ _ (by positivity)] at hh
  exact hh.trans_eq (by ring)

theorem shortTurn_sq (t : ℝ) : shortTurn t ^ 2 ≤ 8*(1-Real.cos t) := by
  have hp := Real.pi_pos
  have hh := Real.cos_le_one_sub_mul_cos_sq (shortTurn_mem t)
  rw [show Real.cos (shortTurn t) = Real.cos t from Real.cos_sub_int_mul_two_pi t _] at hh
  have ha : (1:ℝ)/8 ≤ 2/Real.pi^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_four]
  linarith [mul_le_mul_of_nonneg_right ha (sq_nonneg (shortTurn t))]

theorem shortTurn_period (h : ∀ x i, F (x+Pi.single i (2*Real.pi)) = F x) (u : I → ℝ) :
    F (fun i => shortTurn (u i)) = F u := by
  let z := fun i => round (u i / (2*Real.pi))
  have hp (i : I) : Function.Periodic F (Pi.single i (2*Real.pi)) := fun w => h w i
  have he (S : Finset I) : F (u - ∑ i ∈ S, z i • Pi.single i (2*Real.pi)) = F u := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [sum_insert hi,add_comm,← sub_sub,((hp i).zsmul (z i)).sub_eq,ih]
  refine Eq.trans (congrArg F ?_) (he univ)
  funext i
  rw [Pi.sub_apply,Finset.sum_apply,sum_eq_single i]
  · simp [z,shortTurn,zsmul_eq_mul]
  · intro j _ hj
    simp [Pi.single_eq_of_ne (Ne.symm hj)]
  simp

theorem FlatBound.chord (h : FlatBound F K) (he : ∀ x, F (-x) = F x)
    (hp : ∀ x i, F (x+Pi.single i (2*Real.pi)) = F x) (hc₀ : 0 ≤ c)
    (hn : ∀ i j, 0 ≤ K i j) (hr : ∀ i, ∑ j, K i j ≤ c)
    (hc : ∀ j, ∑ i, K i j ≤ c) (u : I → ℝ) :
    |F u-F 0| ≤ 4*c * ∑ i, (1-Real.cos (u i)) := by
  have hh := h.at_zero he hn hr hc (fun i => shortTurn (u i))
  rw [shortTurn_period hp] at hh
  refine hh.trans ((mul_le_mul_of_nonneg_left
    (sum_le_sum (s:=univ) (fun i _ => shortTurn_sq (u i)))
    (by positivity : (0:ℝ) ≤ c / 2)).trans_eq ?_)
  rw [← mul_sum]
  ring

end Knots

end Exciton
