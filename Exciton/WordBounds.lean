module

public import Exciton.Cost

/-! Finiteness of the initial bound, and reversal of the thermal circle. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

variable {I : Type} [Fintype I] [DecidableEq I]
    {K A : Op I} {n : ℕ} {s β M : ℝ} {x : I}

theorem bit_norm (x : I) (p : Bool) : ‖bit x p‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_def,← NNReal.coe_one,NNReal.coe_le_coe]
  apply Finset.sup_le
  intro i _
  rw [← NNReal.coe_le_coe,NNReal.coe_sum,NNReal.coe_one]
  simp only [coe_nnNorm,bit_apply]
  by_cases h : decide (x ∈ i) = p
  · simp [h,apply_ite norm]
  simp [h]

theorem delay_norm (K : Op I) (hs : 0 ≤ s) :
    ‖exp (s • K)‖ ≤ Real.exp (s * ‖K‖) := by
  rw [Real.exp_eq_exp_ℝ]
  refine (expSeries_hasSum_exp (𝕂 := ℝ) (s • K)).norm_le_of_bounded
    (expSeries_hasSum_exp (𝕂 := ℝ) (s * ‖K‖)) ?_
  intro m
  rw [expSeries_apply_eq,expSeries_apply_eq,norm_smul,Real.norm_of_nonneg (by positivity),
    smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [norm_smul,Real.norm_of_nonneg hs] using norm_pow_le (s • K) m

theorem Run.bound {P : I → Bool → Prop} (h : Run K P n s A) :
    ‖A‖ ≤ Real.exp (s * ‖K‖) := by
  induction h with
  | delay _ hs => exact delay_norm K hs
  | leaf x p _ => simpa using bit_norm x p
  | mul _ _ ih ik =>
    rw [add_mul,Real.exp_add]
    exact (norm_mul_le ..).trans (mul_le_mul ih ik (norm_nonneg _) (Real.exp_pos _).le)

def coarse (K : Op I) (β : ℝ) :=
  ‖(traceLinearMap (Finset I) ℂ ℂ).toContinuousLinearMap‖ * Real.exp (β * ‖K‖)

theorem coarse_bound (K : Op I) (β : ℝ) : Envelope K β (coarse K β) := by
  refine ⟨by unfold coarse; positivity,?_⟩
  intro n A h
  have ht := (traceLinearMap (Finset I) ℂ ℂ).toContinuousLinearMap.le_opNorm A
  refine ht.trans ((mul_le_mul_of_nonneg_left h.bound (norm_nonneg _)).trans ?_)
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))

theorem bit_transpose (x : I) (p : Bool) : (bit x p)ᵀ = bit x (!p) := by
  rw [← bit_adj]
  ext i j
  simp only [transpose_apply,conjTranspose_apply,Complex.star_def,bit_apply]
  split <;> simp

theorem Run.turn {P : I → Bool → Prop} (h : Run K P n s A) :
    Run Kᵀ (fun i b => P i (!b)) n s Aᵀ := by
  induction h with
  | delay _ hs =>
    rw [← Matrix.exp_transpose,transpose_smul]
    exact .delay _ hs
  | leaf x p hx =>
    rw [bit_transpose]
    exact .leaf _ _ (by simpa using hx)
  | mul _ _ ih ik =>
    rw [transpose_mul]
    exact (ik.mul ih).congr (add_comm ..) (add_comm ..) rfl

theorem Envelope.turn (h : Envelope K β M) : Envelope Kᵀ β M := by
  refine ⟨h.1,fun n A ha => ?_⟩
  have ht := ha.turn.word
  rw [transpose_transpose] at ht
  simpa using h.2 _ _ ht

theorem Cost.turn {a : ℝ} (h : Cost K s A a) : Cost Kᵀ s Aᵀ a := by
  refine ⟨h.1,fun f C hc hf => ?_⟩
  refine h.2 (f.comp (Matrix.transposeLinearEquiv (Finset I) (Finset I) ℂ ℂ).toLinearMap) C hc ?_
  exact fun n X hx => hf _ _ hx.turn.word

end Exciton.Cold
