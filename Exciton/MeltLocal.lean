module

public import Exciton.MeltLarge
public import Exciton.CubicWindow

/-! Uniform response across the two complementary particle-number sectors. -/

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


def costCeiling (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] (U w v b' : ℝ) :=
  max (Fintype.card (Point (side (d:=d) s r)):ℝ)
    (max (40000000*strengthScale s b') (1+36*(b'*U/v^2)*w))

def stiffFloor (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] (U v b' : ℝ) :=
  1/(4000*(b'*U/v^2)*Fintype.card (Point (side (d:=d) s r)))

theorem stiff_pos (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] (hu : 0 < U) (hv : 0 < v)
    (hb : 0 < b') : 0 < stiffFloor d s r U v b' := by
  unfold stiffFloor
  positivity

theorem LocalWindow.stiff (hc : LocalWindow d h hu hw ω b b' δ₀ γ u)
    (hb : Chilled s b) (hg : γ ≤ 1/10^94)
    (ht : TwoValues (motifHop (d:=d) h w v) w v) (hv : v ≤ u)
    (hN : ∀ i, 3 ≤ N i) (he : ∀ i, Even (side s r i * N i))
    (hv₀ : roomSize d s r ≤ γ*Fintype.card (Point N))
    (hB : Boreas.Vortex.broad N) (hR : Boreas.Vortex.regular N) (ha : a ∈ Set.Icc b b')
    (hβ : β*v^2 = a*U) (hy : y ∈ Set.Icc δ₀ (1-2*ω))
    (hm : m ≤ Fintype.card (Sites s r N))
    (hy' : |2*(m:ℝ)-Fintype.card (Sites s r N)| = y*Fintype.card (Sites s r N))
    (fit : Tide.FitsBox N (costCeiling d s r U w v b')) (hp : 0 < β) (ρ : Axis d → ℝ) :
    stiffFloor d s r U v b' * (∑ i, (ρ i)^2) ≤ stiffness (specimen h w v N) m U β ρ (-ρ) := by
  obtain ⟨F,_,_,hf,_,_,h₁⟩ := hc a ha y hy
  obtain ⟨n,hn,hx'⟩ := above_half hm hy'
  obtain ⟨⟨δ,K,ε,η,hq,hs⟩,_⟩ := h₁ N hN he hv₀ v β ht.1 hv hβ n hx' 0
  obtain ⟨D⟩ := hb.data h ha.1 hf
  have hn' : n ≤ Fintype.card (Sites s r N) := by unfold related at hn; omega
  have hβ' : β ≤ b'*U/v^2 := (le_div_iff₀ (by have := ht.1; positivity)).mpr
    (hβ.le.trans (mul_le_mul_of_nonneg_right ha.2 hu.le))
  have hK := (face_sum h hu hw hf (by linarith [ha.1,hb.1] : 0 ≤ a)).trans
    (mul_le_mul_of_nonneg_left (show strengthScale s a ≤ strengthScale s b' from
      div_le_div_of_nonneg_right ha.2 (by positivity)) (by norm_num : (0:ℝ) ≤ 40000000))
  have hh := hq.large_stiffness hN rfl hg D hB hR fit (le_max_left ..)
    (hK.trans ((le_max_left ..).trans (le_max_right ..)))
    ((add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hβ' (by norm_num : (0:ℝ) ≤ 36)) hw.le) 1).trans
        ((le_max_right ..).trans (le_max_right ..))) hn' hp (ht.periodic N).le hs ρ
  have hl : stiffFloor d s r U v b' * (∑ i, (ρ i)^2) ≤
      stiffness (specimen h w v N) n U β ρ (-ρ) := by
    apply le_trans _ hh
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left zero_le_one ?_ ?_) (by positivity)
    · change 0 < 4000*β*Fintype.card (Point (side (d:=d) s r))
      positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ' (by norm_num)) (by positivity)
  rcases hn with rfl|hn
  · exact hl
  rw [(Mirror.symmetry (fun i => (hN i).trans (Nat.le_mul_of_pos_left _ (NeZero.pos (side s r i))))
    he (specimen h w v N) hn U β).2.2 _ _]
  exact hl

end Atlas
end Exciton
