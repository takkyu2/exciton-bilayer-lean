module

public import Exciton.DriftAll
public import Exciton.MatchExamples

/-! Uniform constants independent of the field, filling, and volume on the temperature interval. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

open Grove Grove.Fan Torus Magnet Cold Embed Spread Fermi Virtual Coupled Desk
open Layout Thermal Ribbon Expansion Partitioned Clockwork Filter Topology
open scoped Kronecker ComplexConjugate ComplexOrder
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {N : Axis d → ℕ} [∀ i, NeZero (N i)]
    {U w : ℝ} {h : Wide s r} {hu : 0 < U} {hw : 0 < w}

open Reservoir

variable {β a b b' δ₀ F ω γ κ v u y : ℝ} {m n l : ℕ}
open Boreas.Vortex


def cubicFloor (d : Bool) (s r : ℕ) (U w v : ℝ) :=
  ((1/2:ℝ) / amplitudeBound s / (localFactor (U/v^2) U w v
    (2*Fintype.card (Axis d)))^2) ^ (16 ^ moves (side (d:=d) s r) : ℕ)

theorem cubic_pos (d : Bool) (s r : ℕ) (hu : 0 < U) (hw : 0 < w) (hv : 0 < v) :
    0 < cubicFloor d s r U w v := by
  have hL := zero_lt_one.trans_le (localFactor_ge
    (show 0 < U/v^2 by positivity) hu hw.le v (2*Fintype.card (Axis d)))
  have hA := positive_amplitude s
  unfold cubicFloor
  positivity

omit [NeZero s] [NeZero r] in
theorem cubic_le (d : Bool) (h : Wide s r) (U w v : ℝ) (hk : 0 < κ)
    (hk' : κ * Fan.count (Arm d) r ≤ 4) :
    cubicFloor d s r U w v ≤ lowerScale d h (U/v^2) U w v κ (1/2) := by
  unfold cubicFloor lowerScale
  dsimp only
  have hA := positive_amplitude s
  apply pow_le_pow_left₀ (by positivity)
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left
    (by norm_num) (price_pos d s r hk) (price_upper d s r hk hk')) (sq_nonneg _)

def Chilled (s : ℕ) (b : ℝ) :=
  1 ≤ b ∧ ∀ (d : Bool) (K : Axis d → ℝ), (∀ i, strengthScale s b ≤ K i) →
    (∀ i j, K i ≤ 40000000*K j) → Nonempty (CoolingData K)

theorem chilled_exists (s : ℕ) [NeZero s] : ∃ b, Chilled s b := by
  obtain ⟨k,hk,h⟩ := freezing
  refine ⟨max 1 (k*(1024*(s:ℝ))),le_max_left ..,fun d K hl hh => ?_⟩
  have hs : 0 < (s:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have ht : k ≤ strengthScale s (max 1 (k*(1024*(s:ℝ)))) :=
    (le_div_iff₀ (by positivity : 0 < 1024*(s:ℝ))).mpr (le_max_right ..)
  exact h (by rw [dimension]; split <;> decide) (dim_le d) K (fun i => ht.trans (hl i)) hh

theorem Chilled.data (h : Wide s r) (hb : Chilled s b) (ha : b ≤ a)
    (hf : (motif d).Coefficients s r hw hu a F) :
    Nonempty (CoolingData (faceTotal (d:=d) h hu hw a ((motif d).transverse s r hw hu a F))) := by
  have hp := zero_lt_one.trans_le (hb.1.trans ha)
  let J : Axis d → ℝ := faceTotal h hu hw a ((motif d).transverse s r hw hu a F)
  have hj (i) : strengthScale s a ≤ J i := (face_total_bounds h hu hw hf hp.le i).1
  have hl : 0 ≤ strengthScale s a := by unfold strengthScale; positivity
  refine hb.2 d J (fun i => (div_le_div_of_nonneg_right ha (by positivity)).trans (hj i)) ?_
  intro i j
  exact (single_le_sum (f:=J) (fun k _ => hl.trans (hj k)) (mem_univ i)).trans
    ((face_sum h hu hw hf hp.le).trans (mul_le_mul_of_nonneg_left (hj j) (by norm_num)))

end Atlas
end Exciton
