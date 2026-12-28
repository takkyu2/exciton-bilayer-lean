module

public import Exciton.ReservoirCell

/-! Existence, uniqueness and size-independent brackets on the field matching the prescribed mean. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Reservoir

open Filter Topology
variable {t u r s b c B a F L H K ε : ℝ} {n m k : ℕ} {z w : ℂ}

variable {T : Type} [Fintype T] {f : T → Data} {q : T → ℝ}
  {D : Data} {V ω δ η W : ℝ}

namespace Cell
variable (h : Cell D f q b B W V ω K L)
include h

theorem bulk_lower (t : ℝ) :
    (seed L B |t|/(8*L))*V ≤ bulkVar f t := by
  have hp := h.L_pos
  have hr := seed_pos L B |t|
  apply le_trans _ (h.bath.fluctuations h.upper (le_refl |t|)).1
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left h.many hr.le]

theorem positive (t : ℝ) : 0 < bulkVar f t := by
  have hp := h.L_pos
  exact lt_of_lt_of_le (mul_pos (div_pos (seed_pos ..) (by positivity)) h.volume) (h.bulk_lower t)

theorem strict : StrictMono (expected D f) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(rate_expected ..).deriv]
  exact add_pos_of_nonneg_of_pos (D.var_nonneg t) (h.positive t)

theorem initial : expected D f (b*0) = 0 := by
  have hg : D.mean 0 = 0 := h.balanced
  have hl (i : T) : (f i).mean 0 = 0 := (h.bath.blocks i).balanced
  simp [expected,bulkMean,hg,hl]

theorem lower_bound (hf : 0 ≤ F) (hd : δ ≤ η) (he : expected D f (b*F) = η*V/2) :
    cold B K L δ ≤ F := by
  have hp := h.B_pos
  have hk := h.K_ge
  have hl := h.L_pos
  rw [cold,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ h.volume
  linarith [h.lower_tilt hf,mul_le_mul_of_nonneg_right hd h.volume.le]

theorem field_exists (hd : 0 < δ) (ht : δ ≤ η) (he : η ≤ 1-2*ω) :
    ∃ F ∈ Set.Icc (cold B K L δ) (hot ω), expected D f (b*F) = η*V/2 ∧
      ∀ F', expected D f (b*F') = η*V/2 → F' = F := by
  have ht' := hd.trans_le ht
  have hp := h.volume
  have hc : Continuous (fun F => expected D f (b*F)) :=
    (expected_continuous D f).comp (continuous_const.mul continuous_id)
  obtain ⟨F,hF,hf⟩ := intermediate_value_Icc h.hot_pos.le hc.continuousOn
    (show η*V/2 ∈ Set.Icc (expected D f (b*0)) (expected D f (b*hot ω)) from
      ⟨by rw [h.initial]; positivity,h.upper_tilt he⟩)
  refine ⟨F,⟨h.lower_bound hF.1 ht hf,hF.2⟩,hf,fun F' hf' => ?_⟩
  exact mul_left_cancel₀ h.b_pos.ne' (h.strict.injective (hf'.trans hf.symm))

end Cell

end Reservoir

end Exciton
