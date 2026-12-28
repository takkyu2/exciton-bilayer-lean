module

public import Exciton.JettyAll
public import Exciton.CubicLocal

/-! Uniform positive prefactor and exponent for the planar lattice distance. -/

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


def planarPower (d : Bool) (s r : ℕ) :=
  cellPower * (16 ^ moves (side (d:=d) s r) : ℕ)

theorem planarPower_pos (d : Bool) (s r : ℕ) : 0 < planarPower d s r := by
  unfold planarPower cellPower
  positivity




def planarBaseFloor (d : Bool) (s r : ℕ) (U w v : ℝ) :=
  ((1/10:ℝ) / amplitudeBound s / (localFactor (U/v^2) U w v
    (2*Fintype.card (Axis d)))^2) ^ (16 ^ moves (side (d:=d) s r) : ℕ)

theorem planarBase_pos (d : Bool) (s r : ℕ) (hu : 0 < U) (hw : 0 < w) (hv : 0 < v) :
    0 < planarBaseFloor d s r U w v := by
  have hL := zero_lt_one.trans_le (localFactor_ge
    (show 0 < U/v^2 by positivity) hu hw.le v (2*Fintype.card (Axis d)))
  have hA := positive_amplitude s
  unfold planarBaseFloor
  positivity

omit [NeZero s] [NeZero r] in
theorem planarBase_le (d : Bool) (h : Wide s r) (U w v : ℝ) (hk : 0 < κ)
    (hk' : κ * Fan.count (Arm d) r ≤ 4) :
    planarBaseFloor d s r U w v ≤ lowerScale d h (U/v^2) U w v κ (1/10) := by
  unfold planarBaseFloor lowerScale
  dsimp only
  have hA := positive_amplitude s
  apply pow_le_pow_left₀ (by positivity)
  exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left
    (by norm_num) (price_pos d s r hk) (price_upper d s r hk hk')) (sq_nonneg _)


def planarFloor (d : Bool) (s r : ℕ) (U w v : ℝ) :=
  planarBaseFloor d s r U w v / 2 ^ planarPower d s r

theorem planar_pos (d : Bool) (s r : ℕ) (hu : 0 < U) (hw : 0 < w) (hv : 0 < v) :
    0 < planarFloor d s r U w v :=
  div_pos (planarBase_pos d s r hu hw hv) (by positivity)

omit [NeZero s] [NeZero r] in
theorem planar_le (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (hv : 0 < v)
    (hk : 0 < κ) (hk' : κ * Fan.count (Arm d) r ≤ 4) (x y : Sites s r N) :
    planarFloor d s r U w v / (1+(distance x y:ℝ)) ^ planarPower d s r ≤
      lowerScale d h (U/v^2) U w v κ (1/10) /
        (2+(distance (cell (side s r) N x) (cell (side s r) N y):ℝ)) ^ planarPower d s r := by
  rw [planarFloor,div_div,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
  refine (div_le_div_of_nonneg_right (planarBase_le d h U w v hk hk') (by positivity)).trans
    (div_le_div_of_nonneg_left (scale_pos d h hw hu (by positivity : 0 < U/v^2) v hk (by norm_num : (0:ℝ) < 1/10)).le
    (by positivity) (Real.rpow_le_rpow (by positivity) ?_ (planarPower_pos d s r).le))
  have he : (distance (cell (side s r) N x) (cell (side s r) N y):ℝ) ≤ distance x y := by
    exact_mod_cast Spread.cell_le x y
  linarith only [he,Nat.cast_nonneg (α:=ℝ) (distance x y)]

end Atlas
end Exciton
