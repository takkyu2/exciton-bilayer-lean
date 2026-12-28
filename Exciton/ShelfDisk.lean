module

public import Exciton.ShelfClean
public import Exciton.ShelfLog

/-! The microscopic layers extend at every point in the complex disk. -/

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

namespace Tide
open Glide Reservoir Knots Boreas.Vortex Torus.Trails
variable (hN : ∀ i, 3 ≤ N i) {P : Tide h hu hw N} {K ε η γ : ℝ} {ψ z : ℂ}

namespace Settings
variable (q : P.Settings K ε η γ)
include q hN

open Rime Census
variable {ρ : Axis d → ℝ} {t v a : Point N → ℝ} {i j : Point N} {k n : ℕ}

theorem coated (hp : phaseRoom ψ) (hz : ‖z‖ ≤ 2) :
    Coating (P.reduced hN (noneAt N) ψ z) (81920*γ) := by
  have hr := P.rigid hN none_clear ψ z
  have hc := P.reduced_cycle hN (noneAt N) ψ z
  refine ⟨by linarith [q.pos],by linarith [q.upper],hr,?_⟩
  intro i k
  let B := pre (Point N) i
  obtain ⟨ha,hb⟩ := q.halos hN none_clear hp hz i B k
  have he : 128*haloCost γ k = 81920*γ*(1/16:ℝ)^k := by unfold haloCost; ring
  refine ⟨layer_rigid hc hr i B k,layer_cycle hc i B k,
    fun _ _ => layer_bound (distance_same i),?_,?_⟩
  · rw [← he]
    exact fun t => (ha t).trans (by linarith [halo_cost_nn q.pos.le k])
  rw [← he]
  exact hb

theorem site_change (hp : phaseRoom ψ) (hz : ‖z‖ ≤ 2)
    (hg : Rime.chart (side s r) P.ρ a (inside j (3*k+4))) (ht : ∀ x, x ≠ j → t x = v x) :
    let W := P.reduced hN (noneAt N) ψ z
    let W₀ := (P.retune 0).reduced hN (noneAt N) ψ z
    |W v-W t-(W₀ (v+Rime.twice a)-W₀ (t+Rime.twice a))| ≤ fade k := by
  have hn : (insert j (adjacent j)).card ≤ 10 := (card_insert_le ..).trans
    ((Nat.add_le_add_right (adjacent_card j) 1).trans (by decide))
  exact (q.site_stable hN hp hz t).cross_log (q.site_stable hN hp hz v)
    ((q.retuned 0).site_stable hN hp hz (t+Rime.twice a))
    ((q.retuned 0).site_stable hN hp hz (v+Rime.twice a)) q.fader
    (Scene.disk j k) (fun _ ho => Scene.disk_initial k ho) hn
    (q.site_alike hN ψ z t hg) (q.site_alike hN ψ z v hg)
    (P.site_away ψ z ht) ((P.retune 0).site_away ψ z (fun x hx => by simp only [Pi.add_apply,ht x hx]))

theorem change_error (hp : phaseRoom ψ) (hz : ‖z‖ ≤ 2)
    (hn : ∀ b, 6*k+13 ≤ N b) (ht : ∀ x, x ≠ j → t x = v x) :
    let W := P.reduced hN (noneAt N) ψ z
    let W₀ := (P.retune 0).reduced hN (noneAt N) ψ z
    let D := fun y => W y-remake W₀ (angleBond (side s r) P.ρ y)
    |D v-D t| ≤ fade k + Fintype.card (Point N)*(3*fade k) := by
  have hg := angle_step (P:=side s r) (ρ:=P.ρ) (k:=3*k+4) (fun b => by have := hn b; omega) j
  have h₁ := q.site_change hN hp hz hg ht
  have h₂ := ((q.retuned 0).coated hN hp hz).resite hg ht
  dsimp only at h₁ ⊢
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂]

end Settings
end Tide
end Atlas
end Exciton
