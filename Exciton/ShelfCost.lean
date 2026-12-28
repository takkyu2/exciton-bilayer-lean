module

public import Exciton.ShelfDisk
public import Exciton.ShelfLimit

/-! Limits of the comparison costs with the untwisted extension subtracted. -/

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

open Rime Census
variable {ρ : Axis d → ℝ} {t v a : Point N → ℝ} {i j : Point N} {k n : ℕ}

def logCost (P : Tide h hu hw N) (ψ z : ℂ) (n : ℕ) (i : Point N) (t : Point N → ℝ) :=
  costAt ((P.sceneAt ψ z t).cluster n) i (pre (Point N) i)

def logRest (P : Tide h hu hw N) (hN : ∀ i, 3 ≤ N i) (ψ z : ℂ) (n : ℕ)
    (i : Point N) (t : Point N → ℝ) :=
  P.logCost ψ z n i t - pile (P.reduced hN (noneAt N) ψ z) i t

def logAdjusted (P : Tide h hu hw N) (hN : ∀ i, 3 ≤ N i) (ψ z : ℂ) (n : ℕ)
    (i : Point N) (t : Point N → ℝ) :=
  P.logCost ψ z n i t -
    Rime.board ((P.retune 0).reduced hN (noneAt N) ψ z) i (angleBond (side s r) P.ρ t)

def logError (P : Tide h hu hw N) (hN : ∀ i, 3 ≤ N i) (ψ z : ℂ) (t : Point N → ℝ) :=
  P.reduced hN (noneAt N) ψ z t -
    remake ((P.retune 0).reduced hN (noneAt N) ψ z) (angleBond (side s r) P.ρ t)

namespace Settings
variable (q : P.Settings K ε η γ)
include q hN

theorem cost_limit (hp : phaseRoom ψ) (hz : ‖z‖ ≤ 2) (t : Point N → ℝ) :
    Tendsto (fun n => ∑ i, P.logCost ψ z n i t) atTop
      (𝓝 (P.reduced hN (noneAt N) ψ z t - Real.log ‖P.background ψ z‖)) :=
  (q.site_stable hN hp hz t).costs (q.background_ne hp hz)

theorem rest_bound (hp : phaseRoom ψ) (hz : ‖z‖ ≤ 2) (i : Point N) (t : Point N → ℝ) :
    ∀ᶠ n in atTop, |P.logRest hN ψ z n i t| ≤ 7 := by
  filter_upwards [(q.site_stable hN hp hz t).loc] with n hn
  exact (abs_sub ..).trans ((add_le_add (hn.cost_le _ _) ((q.coated hN hp hz).pile_bound i t)).trans
    (by norm_num))

theorem adjusted_limit (hp : phaseRoom ψ) (hz : ‖z‖ ≤ 2) (t : Point N → ℝ) :
    Tendsto (fun n => ∑ i, (P.logAdjusted hN ψ z n i t - (P.retune 0).logRest hN ψ z n i t))
      atTop (𝓝 (P.logError hN ψ z t)) := by
  let W := (P.retune 0).reduced hN (noneAt N) ψ z
  let B := fun i => Rime.board W i (angleBond (side s r) P.ρ t)
  have hl := ((q.cost_limit hN hp hz t).sub_const (∑ i, B i)).sub
    ((((q.retuned 0).cost_limit hN hp hz t)).sub_const (∑ i, pile W i t))
  have hh : (P.retune 0).background ψ z = P.background ψ z := rfl
  rw [hh,((q.retuned 0).coated hN hp hz).exact_pile t] at hl
  simp only [logAdjusted,logRest,sum_sub_distrib]
  convert hl using 2
  unfold logError remake B W
  ring

theorem cost_shift (hp : phaseRoom ψ) (hz : ‖z‖ ≤ 2)
    (hg : Rime.chart (side s r) P.ρ a (inside i (3*k+4))) (t : Point N → ℝ) :
    ∀ᶠ n in atTop, |P.logAdjusted hN ψ z n i t -
      (P.retune 0).logRest hN ψ z n i (t+Rime.twice a)| ≤ 4*fade k := by
  filter_upwards [(q.site_stable hN hp hz t).loc,
    ((q.retuned 0).site_stable hN hp hz (t+Rime.twice a)).loc] with n hn hn'
  have h₁ := hn.cost_compare hn' (by linarith [q.fader]) (Scene.disk i k)
    (q.site_alike hN ψ z t hg n) (Scene.disk_initial k (mem_insert_self ..)) (pre (Point N) i)
  have h₂ := ((q.retuned 0).coated hN hp hz).board_pile hg t
  unfold logAdjusted logRest logCost
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂]

end Settings
end Tide
end Atlas
end Exciton
