module

public import Exciton.BeaconScale

/-! Planar lower bound at every physical pair across the filling interval. -/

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


theorem LocalWindow.planar (hc : LocalWindow d h hu hw ω b b' δ₀ γ u)
    (hd : Fintype.card (Axis d) = 2) (hb : Chilled s b) (hg : γ ≤ 1/10^94)
    (ht : TwoValues (motifHop (d:=d) h w v) w v) (hv : v ≤ u)
    (hN : ∀ i, 3 ≤ N i) (he : ∀ i, Even (side s r i * N i))
    (hv₀ : roomSize d s r ≤ γ*Fintype.card (Point N))
    (hB : Boreas.Vortex.broad N) (hR : Boreas.Vortex.regular N) (ha : a ∈ Set.Icc b b')
    (hβ : β*v^2 = a*U) (hy : y ∈ Set.Icc δ₀ (1-2*ω))
    (hm : m ≤ Fintype.card (Sites s r N))
    (hy' : |2*(m:ℝ)-Fintype.card (Sites s r N)| = y*Fintype.card (Sites s r N))
    (x z : Sites s r N) (hx : x ≠ z) :
    planarFloor d s r U w v / (1 + (distance x z:ℝ)) ^ planarPower d s r ≤
       (G (grid (specimen h w v N)) m U β 0 x z).re := by
  obtain ⟨F,_,_,hf,hk,hk',h₁⟩ := hc a ha y hy
  obtain ⟨n,hn,hx'⟩ := above_half hm hy'
  obtain ⟨⟨δ,K,ε,η,hq,hs⟩,h₂⟩ := h₁ N hN he hv₀ v β ht.1 hv hβ n hx' 0
  obtain ⟨D⟩ := hb.data h ha.1 hf
  have hn' : n ≤ Fintype.card (Sites s r N) := by unfold related at hn; omega
  have hp := ht.1
  have h₃ : U/v^2 ≤ β := by
    rw [div_le_iff₀ (by positivity),hβ]
    exact le_mul_of_one_le_left hu.le (hb.1.trans ha.1)
  have hh := hq.planar_pairs hN hd rfl hg hs D hB hR h₂ hn' (ht.periodic N) hk
    (by positivity : 0 < U/v^2) h₃ x z
  have hl := (planar_le h hu hw hp hk hk' x z).trans hh
  rcases hn with rfl|hn
  · exact hl
  rw [(Mirror.symmetry (fun i => (hN i).trans (Nat.le_mul_of_pos_left _ (NeZero.pos (side s r i))))
    he (specimen h w v N) hn U β).2.1 _ _ hx]
  exact hl

end Atlas
end Exciton
