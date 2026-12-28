module

public import Exciton.PearlSign

/-! A large displacement is charged only for the change in amplitude. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {r h : E → ℝ} {b : E → E} {l m : List E}

variable {φ : (E → ℝ) → ℝ} {U V T : E → ℂ} {q q' : ℂ}
open scoped ComplexConjugate

variable {P : E → ℂ} {α β γ ε τ η κ δ : ℝ}

variable {m₀ n₀ j₀ : ℕ} {l₀ : List E}

variable {L₀ : E →ₗ[ℝ] ℝ} {S₀ : Submodule ℝ E}
open Boreas.Vortex

variable [FiniteDimensional ℝ E]

theorem volts_inner (L₀ : E →ₗ[ℝ] ℝ) (y : E) (q : ℂ) :
    inner ℝ q (volts L₀ y * q) = 0 := by
  have hu := phasor_pure L₀
  have he := ((hu.tone.slope 0 y 0).mul_const q).norm_sq
  simp only [norm_mul,hu.unit,one_mul,zero_smul,add_zero,hu.exact_deriv] at he
  rw [show phasor L₀ 0 = 1 by simp [phasor,volts],one_mul,mul_one] at he
  exact (mul_eq_zero.mp (he.unique (hasDerivAt_const 0 (‖q‖^2)))).resolve_left (by norm_num)

theorem Beam.amplitude (h : Beam W (volts L₀) U α τ) (x w : E) :
    inner ℝ (U x) (pulse U w x) ≤ τ*α*‖W w‖*‖U x‖^2 := by
  have hm := (abs_le.mp (abs_real_inner_le_norm (U x) (rest U (volts L₀ w) w x))).2
  have he := hm.trans (mul_le_mul_of_nonneg_left (h.move w x) (norm_nonneg _))
  rw [rest,inner_sub_right,volts_inner,sub_zero] at he
  exact he.trans_eq (by ring)

theorem Beam.growth (h : Beam W (volts L₀) U α τ) (x w : E) :
    ‖U (x+w)‖ ≤ Real.exp (τ*α*‖W w‖) * ‖U x‖ := by
  let k := τ*α*‖W w‖
  let F := fun s : ℝ => ‖U (x+s • w)‖^2 * Real.exp (-(2*k)*s)
  have hd (s : ℝ) := ((h.tone.slope x w s).norm_sq).fun_mul
    (((hasDerivAt_id' s).const_mul (-(2*k))).exp)
  have hf : Antitone F := by
    apply antitone_of_deriv_nonpos (fun s => (hd s).differentiableAt)
    intro s
    rw [show deriv F s = _ from (hd s).deriv]
    have hh : inner ℝ (U (x+s • w)) (pulse U w (x+s • w)) ≤ k * ‖U (x+s • w)‖^2 :=
      h.amplitude ..
    linarith only [mul_le_mul_of_nonneg_right hh (Real.exp_pos (-(2*k)*s)).le]
  have hv := hf zero_le_one
  simp only [F,one_smul,zero_smul,add_zero,mul_one,mul_zero,Real.exp_zero,Real.exp_neg,
    ← div_eq_mul_inv] at hv
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq (Real.exp _),← Real.exp_add,← two_mul,mul_comm]
  exact (div_le_iff₀ (Real.exp_pos _)).mp hv

end Exciton.Glaze
