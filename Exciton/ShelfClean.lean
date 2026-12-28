module

public import Exciton.ShelfChange
public import Exciton.FloeMicro

/-! Common microscopic data for all counterflow twists and all real angles. -/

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

def retune (P : Tide h hu hw N) (ρ : Axis d → ℝ) := {P with ρ}

def sceneAt (P : Tide h hu hw N) (ψ z : ℂ) (t : Point N → ℝ) :=
  P.atPoint (realLift t) (noneAt N) ψ z

def background (P : Tide h hu hw N) (ψ z : ℂ) :=
  (P.sceneAt ψ z 0).signal ^ Fintype.card (Point N)

theorem off_scene (P : Tide h hu hw N) (ψ z : ℂ) (t a : Point N → ℝ) :
    off a (P.sceneAt ψ z t) = (P.retune 0).sceneAt ψ z (t+Rime.twice a) := by
  have he : Rime.move a (copyAngle s r (realLift t)) = copyAngle s r (realLift (t+Rime.twice a)) := by
    funext j
    simp [Rime.move,copyAngle,realLift,Rime.twice]
  simp only [sceneAt,atPoint,retune,off,he]

theorem site_away (P : Tide h hu hw N) (ψ z : ℂ) (ht : ∀ x, x ≠ j → t x = v x)
    (n : ℕ) (B : Finset (Point N)) (hd : Disjoint (insert j (adjacent j)) B) :
    (P.sceneAt ψ z t).cluster n B = (P.sceneAt ψ z v).cluster n B :=
  (P.sceneAt ψ z t).agree_off (φ:=copyAngle s r (realLift v)) (C:=noneAt N)
    (fun x hx => congrArg Complex.ofReal (ht x hx)) (fun _ _ => rfl) n B hd

namespace Settings
variable (q : P.Settings K ε η γ)
include q

theorem retuned (ρ : Axis d → ℝ) : (P.retune ρ).Settings K ε η γ :=
  ⟨q.signs,q.time,q.fine,q.small,q.pos,q.upper,q.chosen⟩

theorem background_ne (hp : phaseRoom ψ) (hz : ‖z‖ ≤ 2) : P.background ψ z ≠ 0 :=
  pow_ne_zero _ (show (P.sceneAt ψ z 0).signal ≠ 0 from
    (q.disk (θ₀:=realLift 0) (by simp [realLift]) none_clear hp hz).fine.signal_ne hz)

theorem fader : 2*η*2^6 ≤ 1/1000 := by linarith [q.small,q.upper,q.fine.base.error.err]

theorem site_stable (hp : phaseRoom ψ) (hz : ‖z‖ ≤ 2) (t : Point N → ℝ) :
    Knots.Stable adjacent (P.sceneAt ψ z t).cluster 6 (2*η)
      (P.curve hN (realLift t) (noneAt N) ψ z / P.background ψ z) :=
  (q.disk (θ₀:=realLift t) (by simp [realLift]) none_clear hp hz).stable hN hz

include hN in
theorem site_alike (ψ z : ℂ) (t : Point N → ℝ)
    (hg : Rime.chart (side s r) P.ρ a (inside i (3*k+4))) (n : ℕ) :
    alike ((P.sceneAt ψ z t).cluster n) (((P.retune 0).sceneAt ψ z (t+Rime.twice a)).cluster n)
      (Scene.withinDisk i k) := by
  intro B hb
  rw [← off_scene]
  apply Rime.cluster _ _ hN q.signs (entire _) rfl
  apply hg.restrict
  intro x hx
  have := hb x hx
  unfold Scene.withinDisk at this
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

end Settings
end Tide
end Atlas
end Exciton
