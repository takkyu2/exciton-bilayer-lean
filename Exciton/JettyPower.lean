module

public import Exciton.JettyAverage

/-! A small uniform cell exponent from the dyadic loss. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Glaze MeasureTheory Filter Topology Real
variable {A : ι → ℝ} {Λ D R α β γ ε : ℝ} {φ ψ f g : Wind N → ℝ}
    {p w : Wind N} {l₀ : List (Wind N)} {B : ℕ}

abbrev cellPower : ℝ := 1/100000000

theorem upkeep_bound (r : ℕ) :
    upkeep^scaleRank r ≤ (1+(r:ℝ))^cellPower := by
  have he : upkeep ≤ (2:ℝ)^cellPower := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    unfold cellPower upkeep
    exact le_trans (by linarith only [hl]) (Real.add_one_le_exp _)
  refine (pow_le_pow_left₀ (by norm_num [upkeep]) he (scaleRank r)).trans ?_
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm,Real.rpow_natCast_mul
    (by norm_num : (0:ℝ) ≤ 2)]
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast rank_bound r)
    (by norm_num [cellPower])

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem cell_factor (x y : Point N) :
    (1/10:ℝ)/(1+(distance x y:ℝ))^cellPower ≤ 1/(2*(2*branchFactor x y)) := by
  have he := upkeep_bound (distance x y)
  unfold branchFactor expense
  rw [pow_succ]
  have hp : 0 < upkeep := by norm_num [upkeep]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  unfold upkeep at *
  linarith only [he, pow_pos hp (scaleRank (distance x y))]

end Exciton.Boreas.Vortex
