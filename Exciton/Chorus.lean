module

public import Exciton.ScreenSelected
public import Exciton.PlantPoles

/-! The transverse observable is a signed sum of actual on-site pairs on a single island. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder

variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {m n : ℕ}
    {g : Net X E} {U : ℝ} {L : Finset X} {i j : Magnet.Band L}

def chorus (L : Finset X) (b : Bool) := ∑ x, color L x • ferry x b

theorem chorus_up (L : Finset X) (M : Mat (Fixed X m)) :
    chorus L true *ᵥ plant (flat M) = plant (up m L *ᵥ flat M) := by
  simp only [chorus,ferry,sum_mulVec,smul_mulVec]
  conv_lhs => simp only [plant,mulVec_mulVec,channel_mul]
  simp only [plant_up,plant,up,Magnet.raise,sum_mulVec,smul_mulVec,mulVec_sum,mulVec_smul]

theorem chorus_down (L : Finset X) (M : Mat (Fixed X (m+1))) :
    chorus L false *ᵥ plant (flat M) = plant ((up m L)ᴴ *ᵥ flat M) := by
  simp only [chorus,ferry,sum_mulVec,smul_mulVec]
  conv_lhs => simp only [plant,mulVec_mulVec,channel_mul]
  simp only [plant_down,plant,up,Magnet.raise,conjTranspose_sum,conjTranspose_smul,
    Complex.star_def,color_bar,sum_mulVec,smul_mulVec,mulVec_sum,mulVec_smul]

theorem chorus_vacant (L : Finset X) (M : Mat (Fixed X 0)) :
    chorus L false *ᵥ plant (flat M) = 0 := by
  simp only [chorus,ferry,sum_mulVec,smul_mulVec]
  conv_lhs => simp only [plant,mulVec_mulVec,channel_mul,dock_vac]
  simp [channel]

theorem chorus_high (h : Connected g U) (hs : Alternating g L) (he : j.val = L.card) :
    chorus L true *ᵥ Magnet.wave h j = 0 := by
  have hu := h.unit (band_size j)
  rw [Magnet.wave,← dock_slot]
  change chorus L true *ᵥ plant _ = _
  rw [chorus_up,top_weight h hs (band_lo j) he.ge (band_size j) hu.first,plant,mulVec_zero]

theorem chorus_low (h : Connected g U) (hs : Alternating g L) (he : j.val = Lᶜ.card) :
    chorus L false *ᵥ Magnet.wave h j = 0 := by
  have hr := band_hi j
  rcases j with ⟨_|m,hj⟩
  · exact (by rw [Magnet.wave,← dock_slot]; apply chorus_vacant)
  dsimp at he hr
  rw [Magnet.wave,← dock_slot]
  change chorus L false *ᵥ plant (flat (h.vec (show m+1 ≤ _ from hr.trans (card_le_univ _)))) = _
  rw [chorus_down,bottom_weight h hs (by omega) hr (h.unit _).first,plant,mulVec_zero]

theorem chorus_step (h : Connected g U) (hs : Alternating g L) (he : i.val = j.val+1) :
    chorus L true *ᵥ Magnet.wave h j = (rung L j.val:ℂ) • Magnet.wave h i ∧
    chorus L false *ᵥ Magnet.wave h i = (rung L j.val:ℂ) • Magnet.wave h j := by
  have hl := band_lo j
  have hr := band_hi i
  rcases i with ⟨n,hi⟩
  dsimp at he hr
  subst n
  let hj := (Nat.le_succ j.val).trans (hr.trans (card_le_univ _))
  let hi' := hr.trans (card_le_univ _)
  simp only [Magnet.wave,← dock_slot]
  change chorus L true *ᵥ plant (flat (h.vec hj)) = _ • plant (flat (h.vec hi')) ∧
    chorus L false *ᵥ plant (flat (h.vec hi')) = _ • plant (flat (h.vec hj))
  rw [chorus_up,chorus_down,rung_up h hs hl hr (h.unit hj) (h.unit hi'),
    rung_down h hs hl hr (h.unit hj) (h.unit hi')]
  simp only [plant,mulVec_smul,and_self]

end Embed

end Exciton
