module

public import Exciton.BeaconSeed

/-! A common positive upper exponent throughout the interval of inverse temperatures. -/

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


def upperPower (U w v b' : ℝ) := 1 / (128 * (1 + (b'*U/v^2)*w))

theorem upperPower_pos (hu : 0 < U) (hw : 0 < w) (hv : 0 < v) (hb : 0 < b') :
    0 < upperPower U w v b' := by
  unfold upperPower
  positivity

omit [NeZero r] in
theorem bounded_above (hd : Fintype.card (Axis d) = 2)
    (hN : ∀ i, 3 ≤ N i) (ht : TwoValues (motifHop (d:=d) h w v) w v)
    (hm : m ≤ Fintype.card (Sites s r N))
    (hu : 0 < U) (hw : 0 < w) (hβ : 0 < β) (ha : β*v^2/U ≤ b')
    (x z : Sites s r N) :
    ‖G (grid (specimen h w v N)) m U β 0 x z‖ ≤
      (1+(distance x z:ℝ)) ^ (-upperPower U w v b') := by
  have hv := ht.1
  have hl : β ≤ b'*U/v^2 := (le_div_iff₀ (by positivity)).mpr ((div_le_iff₀ hu).mp ha)
  refine (algebraic hd (fun i => (hN i).trans (Nat.le_mul_of_pos_left _ (NeZero.pos (side s r i))))
    (specimen h w v N) hw.le (ht.periodic N).le hm U hβ.le 0 x z).trans ?_
  exact Real.rpow_le_rpow_of_exponent_le (by simp) (neg_le_neg
    (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_right hl hw.le) _) (by norm_num))))

end Atlas
end Exciton
