module

public import Exciton.BeaconWindow
public import Exciton.BeaconMatch
public import Exciton.MeltModel

/-! Unconditional excitonic order, algebraic decay, stiffness, and an insulating comparison. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false


open Atlas Torus Filter

theorem bilayer_proof : BilayerPhases := by
  intro n hn hn' ω δ B ho hω hδ hB p q inst hp hpq ha
  obtain ⟨d,rfl⟩ : ∃ d : Bool, n = Fintype.card (Axis d) := by
    rcases (show n = 2 ∨ n = 3 by omega) with h|h
    · exact ⟨false,by rw [dimension,h]; decide⟩
    · exact ⟨true,by rw [dimension,h]; decide⟩
  obtain ⟨hy,h₁⟩ := skew_interior hp hpq ha
  let ω₀ := min ω ((1-skew p q)/2)
  let δ₀ := min δ (skew p q)
  have h₀ : 0 < ω₀ := lt_min ho (by linarith)
  have h₀' : ω₀ ≤ ω := min_le_left ..
  have hδ' : 0 < δ₀ := lt_min hδ hy
  have hs : skew p q ∈ Set.Icc δ₀ (1-2*ω₀) :=
    ⟨min_le_right ..,by linarith [show ω₀ ≤ (1-skew p q)/2 from min_le_right ..]⟩
  obtain ⟨s,ht⟩ := exists_nat_gt (max 8 (1352 * Reservoir.hot ω₀))
  obtain ⟨h₈,ht⟩ := max_lt_iff.mp ht
  have hs₀ : 8 ≤ s := by exact_mod_cast h₈.le
  let : NeZero s := ⟨by omega⟩
  obtain ⟨b,hb⟩ := chilled_exists s
  let γ : ℝ := 1/10^94
  have hg : 0 < γ := by unfold γ; positivity
  have hB' : b ≤ B*b := le_mul_of_one_le_left (by linarith [hb.1]) hB.le
  have hw : (0:ℝ) < 2 := by norm_num
  obtain ⟨r,hr,hfit⟩ := ((eventually_gt_atTop 0).and (local_window d hw h₀ (h₀'.trans hω)
    hs₀ ht.le hb.1 hB' hδ' hg (by norm_num [γ]))).exists
  let : NeZero r := ⟨hr.ne'⟩
  obtain ⟨Δ,hΔ,hfit⟩ := hfit
  refine ⟨Axis d,inferInstance,inferInstance,rfl,xDir d,side s r,inferInstance,b,min Δ Cold.scale,
    hb.1,lt_min hΔ insulation_proof.1.1,min_le_right ..,?_⟩
  intro U hu hU
  obtain ⟨hU₀,hUc⟩ := le_min_iff.mp hU
  obtain ⟨⟨u,hu',h₂,hc⟩,_,hw'⟩ := hfit U hu hU₀
  refine ⟨min u (insulatorCutoff q),lt_min hu' (insulation_proof.1.2 q),min_le_right ..,?_⟩
  intro v hv hv₀
  obtain ⟨hv',hvc⟩ := le_min_iff.mp hv₀
  have hw'' := hw' v hv (hv'.trans_lt h₂)
  have h₃ := hc.phase hb le_rfl hg hw'' hv'
  exact ⟨motifHop (wide hs₀ r) 2 v,cubicFloor d s r U 2 v,
    stiffFloor d s r U v (B*b),planarFloor d s r U 2 v,upperPower U 2 v (B*b),
    planarPower d s r,seedFloor s,hw'',dispersion_proof _ _ _ _ _ hw'',
    cubic_pos d s r hu hw hv,stiff_pos d s r hu hv (by linarith [hb.1] : 0 < B*b),
    planar_pos d s r hu hw hv,upperPower_pos hu hw hv (by linarith [hb.1] : 0 < B*b),
    planarPower_pos d s r,seed_pos s,
    h₃.shrink h₀' (min_le_left ..),
    h₃.matched hp hpq ha hn hn' (xDir d) hv hvc hu hUc hs⟩

end Exciton
