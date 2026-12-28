module

public import Exciton.HeatLinear

/-! From a finite weak hop to the entire two-spin heat operator at the exchange temperature. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y E R : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype E] [Fintype R] {g : Net X E} {f : Net Y R}
    {m n : ℕ} {U : ℝ} {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}

variable {δ β t b : ℝ} {z : ℂ}

def localRadius (h : Connected g U) (k : Connected f U) (L : Finset X) (O' : Finset Y)
    (C : Matrix X Y ℂ) (z : ℂ) :=
  min (1 / (1 + ‖localTurn h k L O' C z‖)) (productGap h k L O' / 2 / (1 + ‖threaded C z‖))

def localSlope (h : Connected g U) (k : Connected f U) (L : Finset X) (O' : Finset Y)
    (C : Matrix X Y ℂ) (z : ℂ) (b : ℝ) :=
  linearLoss (productGap h k L O') (unionH g f U) (threaded C z) (localTurn h k L O' C z) b

theorem band_inhabited (hx : Lᶜ.card ≤ L.card) : Nonempty (Magnet.Band L) :=
  ⟨⟨L.card,mem_Icc.mpr ⟨hx,le_rfl⟩⟩⟩

theorem radius_pos (h : Connected g U) (hs : Alternating g L) (hx : Lᶜ.card ≤ L.card)
    (k : Connected f U) (ks : Alternating f O') (hy : O'ᶜ.card ≤ O'.card)
    (C : Matrix X Y ℂ) (z : ℂ) : 0 < localRadius h k L O' C z := by
  have := (product_gap h hs hx k ks hy).pos
  unfold localRadius
  positivity

set_option maxHeartbeats 1000000 in
theorem thermal_contact (h : Connected g U) (hs : Alternating g L) (hx : Lᶜ.card ≤ L.card)
    (k : Connected f U) (ks : Alternating f O') (hy : O'ᶜ.card ≤ O'.card)
    (hc : Aligned L O' C δ) (hz : z ≠ 0)
    (ht : |t| ≤ localRadius h k L O' C z) (hβ : 0 < β) (hb : 0 < b) (he : β*t^2 = b) :
    ‖exp ((-β) • coupled g f U C z t) -
      productFrame h k L O' * exp ((-b) • phasedLaw h k L O' C δ z) * (productFrame h k L O')ᴴ‖ ≤
      localSlope h k L O' C z b * |t| := by
  let _ := band_inhabited hx
  let _ := band_inhabited hy
  have hp := product_gap h hs hx k ks hy
  rw [localRadius,le_min_iff,le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)] at ht
  have h1 : |t| ≤ 1 := by nlinarith [ht.1,abs_nonneg t,norm_nonneg (localTurn h k L O' C z)]
  have h2 : |t| * ‖localTurn h k L O' C z‖ ≤ 1 := by nlinarith [ht.1,abs_nonneg t]
  have h3 : |t| * ‖threaded C z‖ ≤ productGap h k L O' / 2 := by nlinarith [ht.2,abs_nonneg t]
  have hh := original_heat hp (threaded_vanish h k L O' C z) rfl h2 h3 hβ
  rw [smul_smul,neg_mul,he] at hh
  rw [← phased_compress h hs k ks hc hz]
  exact hh.trans (heat_linear _ _ _ hp.pos he hb hβ h1)


end Virtual

end Exciton
