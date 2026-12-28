module

public import Exciton.FlintNote
public import Exciton.FlintLens

/-! The same chart simultaneously discharges physical contacts and every mixed boundary contact. -/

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
namespace Rime

open Flint Helix
variable (a : Point N → ℝ) {o : Point N} {i : BlockId s r N} {j : Rack d s r}
    {κ t F : ℝ} {x y z : ℂ} {O : Finset (Point N)} {θ : BlockId s r N → ℂ}
    {l : List (Event N)} {n : ℕ} {S : Finset (Beats (Event N) n)}

variable {B Q : Finset (Point N)} {ρ : Axis d → ℝ} {e : Event N} {P : Axis d → ℕ}

variable {a} {j₀ : BayPair h hu hw N} {I : Finset (BayPair h hu hw N)}
    {R : Finset (Place s r N)} {D : Scene h hu hw N}

theorem steps (h : Wide s r) (hu : 0 < U) (hw : 0 < w) :
    Routed (building h hu hw N).label (station h hu hw N) (routes h hu hw N) (assign h hu hw N) :=
  (Tile.external (plan h hu hw d) N).directs

theorem chart.contact (hg : chart (side s r) ρ a B) (hN : ∀ i, 3 ≤ N i)
    (hx : ((station h hu hw N).l j₀).2 ∈ B) :
    phaseAt h hu hw N ρ j₀ = lifts a ((station h hu hw N).l j₀) -
      lifts a ((station h hu hw N).r j₀) :=
  hg.oriented hN hx (contact_step h hu hw j₀)

theorem chart.bond (hg : chart (side s r) ρ a B) (hN : ∀ i, 3 ≤ N i)
    (hx : ∀ p ∈ (station h hu hw N).ends j₀, p.2 ∈ B)
    (p : BayEdge h hu hw N) (hp : assign h hu hw N p = j₀) :
    cellAngle h hu hw N ρ p = lifts a ((building h hu hw N).label ((routes h hu hw N).dst p)) -
      lifts a ((building h hu hw N).label ((routes h hu hw N).src p)) := by
  obtain ⟨hl,hr⟩ := (steps (N:=N) h hu hw).at_ends hp
  have he := hg.oriented hN (hx _ hl) (ends_step h hu hw hl hr)
  rw [cellAngle,Tile.phase_at_bond hN]
  unfold lifts
  rw [Tile.label,Tile.label] at he ⊢
  exact he

theorem chart.edit (hg : chart (side s r) ρ a (touches h hu hw Q)) (hN : ∀ i, 3 ≤ N i)
    (δ : BayPair h hu hw N → ℝ) (t : ℝ) (I : Finset (BayPair h hu hw N)) (z w : ℂ) :
    rotate (joint (building h hu hw N) (lifts a) (basis h hu hw N))
      (revise h hu hw ρ δ t I Q z w) = revise h hu hw 0 δ t I Q z w := by
  have hp : ∀ i ∈ Layout.incident (station h hu hw N) (fullCells s r Q),
      phaseAt h hu hw N ρ i = lifts a ((station h hu hw N).l i) -
        lifts a ((station h hu hw N).r i) := by
    intro i hi
    apply hg.contact hN
    exact on_board.mp (touched_cover h hu hw Q (mem_biUnion.mpr ⟨i,hi,by simp [Links.ends]⟩))
  have hz : phaseAt h hu hw N 0 = 0 := by
    funext i; simp [phaseAt,Tile.orientedPhase,Tile.straight]
  rw [revise,revise,hz]
  exact revision _ _ _ hp _ _ _ _ _ _ _

end Rime

end Atlas
end Exciton
