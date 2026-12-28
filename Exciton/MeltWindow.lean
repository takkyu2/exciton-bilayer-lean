module

public import Exciton.MeltLocal
public import Exciton.MeltSpec

/-! Both conclusions hold for the same cell, temperature, filling, and box. -/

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


theorem LocalWindow.response {B : ℝ} (hc : LocalWindow d h hu hw ω b (B*b) δ₀ γ u)
    (hb : Chilled s b) (hg : γ ≤ 1/10^94) (hg' : 0 < γ)
    (ht : TwoValues (motifHop (d:=d) h w v) w v) (hv : v ≤ u) :
    BrightWindow (side (d:=d) s r) (motifHop h w v) U v ω δ₀ B b (cubicFloor d s r U w v)
      (stiffFloor d s r U v (B*b)) := by
  obtain ⟨M,hM⟩ := exists_nat_gt (roomSize d s r / γ)
  obtain ⟨l₁,h₁',hf⟩ := Tide.fit_uniform d (costCeiling d s r U w v (B*b))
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
  constructor
  · intro β hp ha ρ
    exact hc.stiff hb hg ht hv hN he' hr h₁ h₂ ha (div_mul_cancel₀ _ hu.ne').symm hy₀ hm
      (div_mul_cancel₀ _ hV.ne').symm (hf l (max_le_iff.mp hl).1) hp ρ
  intro hd β _ ha x z hx
  exact hc.cubic hd hb hg ht hv hN he' hr h₁ h₂ ha (div_mul_cancel₀ _ hu.ne').symm hy₀ hm
    (div_mul_cancel₀ _ hV.ne').symm x z hx

end Atlas
end Exciton
