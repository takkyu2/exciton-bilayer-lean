module

public import Exciton.ReservoirBank

/-! Field endpoints for an imbalanced cell including the two large spins. -/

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

structure Cell (D : Data) (f : T → Data) (q : T → ℝ) (b B W V ω K L : ℝ) : Prop where
  volume : 0 < V
  interior : 0 < ω
  narrow : ω ≤ 1/2
  heavy : 1 ≤ b
  upper : b ≤ B
  lower : (1-ω)*V ≤ population q
  total : population q ≤ V
  bath : Bank f q b L
  size : 1 ≤ L
  core : D.Bounded W
  balanced : D.Balanced
  compare : W^2 ≤ K*V

def hot (ω : ℝ) := 128/ω
def cold (B K L δ : ℝ) := δ/(2*B*(K+L))

namespace Cell
variable (h : Cell D f q b B W V ω K L)
include h

theorem b_pos : 0 < b := zero_lt_one.trans_le h.heavy
theorem B_pos : 0 < B := h.b_pos.trans_le h.upper
theorem L_pos : 0 < L := zero_lt_one.trans_le h.size

theorem K_ge : 0 ≤ K :=
  nonneg_of_mul_nonneg_left ((sq_nonneg _).trans h.compare) h.volume

theorem hot_pos : 0 < hot ω := div_pos (by norm_num) h.interior

theorem cold_pos (hd : 0 < δ) : 0 < cold B K L δ :=
  div_pos hd (mul_pos (mul_pos (by norm_num) h.B_pos) (add_pos_of_nonneg_of_pos h.K_ge h.L_pos))

theorem full : V/2 ≤ population q := by
  have hp := h.volume
  apply le_trans _ h.lower
  nlinarith [h.narrow]

theorem many : V/2 ≤ Fintype.card T * L := h.full.trans h.bath.size

theorem upper_tilt (he : η ≤ 1-2*ω) : η*V/2 ≤ expected D f (b*hot ω) := by
  have ht := h.hot_pos
  have hp := h.volume
  have hu : ω * hot ω = 128 := mul_div_cancel₀ _ h.interior.ne'
  have hh : ω*V/2 ≤ population q/2-η*V/2 := by nlinarith [h.lower]
  have he := h.bath.saturation (hot ω)
  have hd := D.mean_nonneg h.balanced (mul_pos h.b_pos ht).le
  apply le_of_mul_le_mul_left _ ht
  rw [expected]
  linarith [mul_le_mul_of_nonneg_left hh ht.le,congrArg (fun c => c*V) hu,h.total,
    mul_nonneg ht.le hd]

theorem lower_tilt (ht : 0 ≤ F) :
    expected D f (b*F) ≤ (K+L)*V*(B*F) := by
  have hf := mul_nonneg h.b_pos.le ht
  have hs := D.mean_le h.balanced h.core hf
  have hh := h.bath.capacity hf
  have hp := h.L_pos
  rw [expected,add_mul,add_mul]
  apply add_le_add
  · exact hs.trans (mul_le_mul h.compare (mul_le_mul_of_nonneg_right h.upper ht)
      hf ((sq_nonneg _).trans h.compare))
  exact hh.trans (mul_le_mul (mul_le_mul_of_nonneg_left h.total hp.le)
    (mul_le_mul_of_nonneg_right h.upper ht) hf (mul_pos hp h.volume).le)

end Cell

end Reservoir

end Exciton
