module

public import Exciton.BeaconScale

/-! An explicit small exponent survives on at least one pair per two different cells. -/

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


def seedFloor (s : ℕ) := (1/10:ℝ) / amplitudeBound s

theorem seed_pos (s : ℕ) : 0 < seedFloor s :=
  div_pos (by norm_num) (positive_amplitude _)

theorem LocalWindow.planar_seed (hc : LocalWindow d h hu hw ω b b' δ₀ γ u)
    (hd : Fintype.card (Axis d) = 2) (hb : Chilled s b) (hg : γ ≤ 1/10^94)
    (ht : TwoValues (motifHop (d:=d) h w v) w v) (hv : v ≤ u)
    (hN : ∀ i, 3 ≤ N i) (he : ∀ i, Even (side s r i * N i))
    (hv₀ : roomSize d s r ≤ γ*Fintype.card (Point N))
    (hB : Boreas.Vortex.broad N) (hR : Boreas.Vortex.regular N) (ha : a ∈ Set.Icc b b')
    (hβ : β*v^2 = a*U) (hy : y ∈ Set.Icc δ₀ (1-2*ω))
    (hm : m ≤ Fintype.card (Sites s r N))
    (hy' : |2*(m:ℝ)-Fintype.card (Sites s r N)| = y*Fintype.card (Sites s r N))
    (hpβ : 0 < β) {o t : Point N} (ho : o ≠ t) :
    ∃ x z : Sites s r N, cell (side s r) N x = o ∧ cell (side s r) N z = t ∧
      seedFloor s / (1+(distance o t:ℝ)) ^ cellPower ≤
        (G (grid (specimen h w v N)) m U β 0 x z).re := by
  obtain ⟨F,_,_,hf,hk,hk',h₁⟩ := hc a ha y hy
  obtain ⟨n,hn,hx'⟩ := above_half hm hy'
  obtain ⟨⟨δ,K,ε,η,hq,hs⟩,h₂⟩ := h₁ N hN he hv₀ v β ht.1 hv hβ n hx' 0
  obtain ⟨D⟩ := hb.data h ha.1 hf
  have hn' : n ≤ Fintype.card (Sites s r N) := by unfold related at hn; omega
  have hh := hq.planar_contrast hN hd rfl hg hs D hB hR h₂ hn' ho true true
  obtain ⟨x,z,hx,hz,hg'⟩ := contrast_seed (h:=h) (hu:=hu) (w:=w) hN hn' hpβ.le hk v o t true true
  refine ⟨x,z,hx,hz,?_⟩
  have hl := (div_le_div_of_nonneg_right hh (price_pos d s r hk).le).trans hg'
  rw [div_right_comm] at hl
  have hl' := (div_le_div_of_nonneg_right (div_le_div_of_nonneg_left
    (by norm_num : (0:ℝ) ≤ 1/10) (price_pos d s r hk) (price_upper d s r hk hk'))
    (by positivity)).trans hl
  rcases hn with rfl|hn
  · exact hl'
  have hne : x ≠ z := by
    rintro rfl
    exact ho (hx.symm.trans hz)
  rw [(Mirror.symmetry (fun i => (hN i).trans (Nat.le_mul_of_pos_left _ (NeZero.pos (side s r i))))
    he (specimen h w v N) hn U β).2.1 _ _ hne]
  exact hl'

end Atlas
end Exciton
