module

public import Exciton.MeltWindow
public import Exciton.BeaconLaws
public import Exciton.BeaconUpper
public import Exciton.BeaconLocal

/-! The same two hopping magnitudes give all the estimates throughout a filling interval. -/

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


theorem LocalWindow.phase {B : ℝ} (hc : LocalWindow d h hu hw ω b (B*b) δ₀ γ u)
    (hb : Chilled s b) (hg : γ ≤ 1/10^94) (hg' : 0 < γ)
    (ht : TwoValues (motifHop (d:=d) h w v) w v) (hv : v ≤ u) :
    PhaseWindow (side (d:=d) s r) (motifHop h w v) U v ω δ₀ B b (cubicFloor d s r U w v)
      (stiffFloor d s r U v (B*b)) (planarFloor d s r U w v) (upperPower U w v (B*b))
      (planarPower d s r) (seedFloor s) := by
  obtain ⟨M,hM⟩ := exists_nat_gt (roomSize d s r / γ)
  obtain ⟨l₀,h₀⟩ := hc.response hb hg hg' ht hv
  let l₁ := max 3 l₀
  have h₁' : 3 ≤ l₁ := le_max_left ..
  refine ⟨max l₁ M,?_⟩
  intro l hl inst he V m hm hy
  let N : Axis d → ℕ := fun _ => l
  have hN (i) : 3 ≤ N i := h₁'.trans (max_le_iff.mp hl).1
  have hV : 0 < (V:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have he' (i) : Even (side s r i*N i) := he.mul_left _
  have hcard : M ≤ Fintype.card (Point N) :=
    (max_le_iff.mp hl).2.trans (enough_cells (N:=N) (xDir d))
  have hr : roomSize d s r ≤ γ*Fintype.card (Point N) := by
    rw [mul_comm]
    exact (div_le_iff₀ hg').mp (hM.le.trans (by exact_mod_cast hcard))
  have h₁ := broad_uniform (by rw [dimension]; split <;> decide : 2 ≤ Fintype.card (Axis d)) l (N:=N) (fun _ => rfl)
  have h₂ := regular_uniform (dim_le d) (k:=l) (N:=N) (fun _ => rfl)
  let y := |2*(m:ℝ)-V| / (V:ℝ)
  have hy₀ : y ∈ Set.Icc δ₀ (1-2*ω) := ⟨(le_div_iff₀ hV).mpr hy.1,(div_le_iff₀ hV).mpr hy.2⟩
  have hr₀ := h₀ l ((le_max_right 3 l₀).trans (max_le_iff.mp hl).1) he m hm hy
  have hp₀ : Fintype.card (Axis d) = 2 →
      PlanarBox (side (d:=d) s r) (motifHop h w v) U v B b (planarFloor d s r U w v)
        (upperPower U w v (B*b)) (planarPower d s r) (seedFloor s) l m := by
    intro hd β hp ha
    constructor
    · intro x z hx
      exact ⟨hc.planar hd hb hg ht hv hN he' hr h₁ h₂ ha (div_mul_cancel₀ _ hu.ne').symm hy₀ hm
        (div_mul_cancel₀ _ hV.ne').symm x z hx, bounded_above hd hN ht hm hu hw hp ha.2 x z⟩
    intro o t ho
    exact hc.planar_seed hd hb hg ht hv hN he' hr h₁ h₂ ha (div_mul_cancel₀ _ hu.ne').symm hy₀ hm
      (div_mul_cancel₀ _ hV.ne').symm hp ho
  exact ⟨hr₀,hp₀,mode_box hu (cubic_pos d s r hu hw ht.1) (seed_pos s)
    (hN (xDir d)) (xDir d) hm hr₀ hp₀⟩

end Atlas
end Exciton
