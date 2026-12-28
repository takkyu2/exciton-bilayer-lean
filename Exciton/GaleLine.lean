module

public import Exciton.GaleDeficit

/-! Loss on the last star by comparing the density at t and t/2. -/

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

variable {G : Wind N → Wind N} {H : Wind N → Wind N →ₗ[ℝ] Wind N}

theorem deficit_small (hc : Cold B D R Λ) (hp : |pairSignal A x y p| ≤ 64) (t : ℝ) :
    deficit A Λ x y (t • p) ≤ t^2/1000000 := by
  have hl : 10^10 ≤ Λ := by
    nlinarith only [hc.large,hc.positive,Nat.cast_nonneg (α:=ℝ) B]
  have hu : |2*π * pairSignal A x y p / Λ| ≤ 1/1000 := by
    rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < 2*π),abs_of_pos hc.positive,
      div_le_iff₀ hc.positive]
    have := mul_le_mul (by linarith only [Real.pi_lt_four] : 2*π ≤ 8) hp
      (abs_nonneg _) (by norm_num)
    linarith
  have hh := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs] at hh
  rw [deficit,map_smul,smul_eq_mul,show 2*π*(t*pairSignal A x y p)/Λ =
    t*(2*π*pairSignal A x y p/Λ) by ring]
  have hf := Real.one_sub_sq_div_two_le_cos (x:=t*(2*π*pairSignal A x y p/Λ))
  rw [mul_pow] at hf
  linarith only [hf,mul_le_mul_of_nonneg_left hh (sq_nonneg t),sq_nonneg t]

theorem jet_halve (hj : Jet ψ G H (1/16)) (hp : ‖p‖ = 1)
    (hz : dot p (G 0) = 0) (t : ℝ) :
    (t^2/4) * shell ψ (t • p) ≤ shell ψ ((t/2) • p) := by
  have ht (r : ℝ) := hj.cost (r • p) (by rw [dot_swap,map_smul,dot_swap _ p, hz,smul_zero])
  have ht' (r : ℝ) := abs_le.mp (ht r)
  simp only [norm_smul,Real.norm_eq_abs,hp,mul_one,sq_abs] at ht'
  rw [shell_cost,shell_cost]
  calc
    _ ≤ exp (t^2/4) * exp (-totalCost ψ (t • p)) :=
      mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp (t^2/4)]) (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add,exp_le_exp]
      linarith only [ht' t,ht' (t/2),sq_nonneg t]

theorem deficit_line (hj : Jet ψ G H (1/16)) (hp : ‖p‖ = 1)
    (hz : dot p (G 0) = 0) (hc : Cold B D R Λ) (hs : |pairSignal A x y p| ≤ 64) :
    (∫ t : ℝ, deficit A Λ x y (t • p) * shell ψ (t • p)) ≤
      1/125000 * ∫ t : ℝ, shell ψ (t • p) := by
  have hf : Frame [p] := ⟨by simpa using hp,by simp⟩
  have ha := (hf.resolve hj le_rfl).1
  rw [Admits] at ha
  have hi : Integrable (fun t : ℝ => shell ψ (t • p)) := by simpa using ha.1 0
  have hh := hi.comp_div (by norm_num : (2:ℝ) ≠ 0)
  refine le_trans (b:=∫ t : ℝ, 1/250000 * shell ψ ((t/2) • p)) ?_ ?_
  · apply integral_mono_of_nonneg
      (Eventually.of_forall fun t => mul_nonneg (deficit_range ..).1 (exp_pos _).le)
      (hh.const_mul _)
    refine Eventually.of_forall fun t => ?_
    exact (mul_le_mul_of_nonneg_right (deficit_small hc hs t) (shell_pos ψ _).le).trans
      (by linarith only [jet_halve hj hp hz t])
  rw [integral_const_mul,Measure.integral_comp_div (fun t : ℝ => shell ψ (t • p)),smul_eq_mul]
  norm_num
  exact le_of_eq (by ring)

end Exciton.Boreas.Vortex
