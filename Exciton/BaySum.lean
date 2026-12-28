module

public import Exciton.BayColors
public import Exciton.PortSum
public import Exciton.GridTiled

/-! Exact reindexing of the physical spin network, with one fixed inactive shift for all counterflow twists. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Atlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

open Grove Grove.Fan
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b u : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {p q : Spot} {t v : ℤ} {x y : Wood d s r}

open Torus
variable {i₀ i₁ : Axis d}

variable {c c' : Full d s r} {a₀ a₁ : Cell d s r}

open Magnet Cold Embed Spread
variable {U w : ℝ} {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
  {e f : Duo d s r} {l : Lone d s r}

variable {m n : Twig d s r} {j₁' : Plot d s r}

variable {i₂ : Axis d}

open Fermi Virtual

variable {N : Axis d → ℕ} [∀ i, NeZero (N i)] {o o' o₀ o₁ : Point N}
    {l' : Lone d s r}

variable {v₀ v₁ : Channel s r N} {z₀ z₁ : SmallEdge d s r}
    {a₂ a₃ : Place s r N}

variable {j₂ : BayPair h hu hw N} {g₀ : BayEdge h hu hw N} {hN : ∀ i, 3 ≤ N i}

def phaseAt (h : Wide s r) (hu : 0 < U) (hw : 0 < w)
    (N : Axis d → ℕ) [∀ i, NeZero (N i)] (ρ : Axis d → ℝ) (j : BayPair h hu hw N) :=
  Tile.orientedPhase (side s r) ρ ((station h hu hw N).r j).2 ((station h hu hw N).l j).2

def cellAngle (h : Wide s r) (hu : 0 < U) (hw : 0 < w)
    (N : Axis d → ℕ) [∀ i, NeZero (N i)] (ρ : Axis d → ℝ) (j : BayEdge h hu hw N) :=
  Tile.cellPhase (side s r) N ρ j.val

def SignsAt (h : Wide s r) (hu : 0 < U) (hw : 0 < w)
    (N : Axis d → ℕ) [∀ i, NeZero (N i)] (δ : BayPair h hu hw N → ℝ) :=
  ∀ ρ : Axis d → ℝ, (building h hu hw N).Phases (station h hu hw N)
    (routes h hu hw N) (assign h hu hw N) (cellAngle h hu hw N ρ) δ (phaseAt h hu hw N ρ)

theorem sign_choice (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (hN : ∀ i, 3 ≤ N i)
    (he : ∀ i, Even (side s r i * N i)) : ∃ δ, SignsAt h hu hw N δ := by
  have hc := (complete h hu hw d).checkerboard hN he 1
  choose δ hδ using (building h hu hw N).match_color hc (station h hu hw N) (assign h hu hw N)
  exact ⟨δ,fun ρ => ⟨hδ,Tile.uniform_steps _ hN _ _ ρ⟩⟩

def chargeShift (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (hN : ∀ i, 3 ≤ N i) :=
  (building h hu hw N).closedPart (station h hu hw N)
    (routes h hu hw N) (assign h hu hw N) (parcel h hu hw hN)

def contribution (h : Wide s r) (hu : 0 < U) (hw : 0 < w) (hN : ∀ i, 3 ≤ N i)
    (ρ : Axis d → ℝ) (v : Channel s r N) :=
  (building h hu hw N).effect (routes h hu hw N) (assign h hu hw N) (parcel h hu hw hN v)
    (source v) (target v) 1 (Tile.orientedPhase (side s r) ρ (target v).2 (source v).2)

theorem compressed {δ : BayPair h hu hw N → ℝ} (hd : SignsAt h hu hw N δ)
    (hN : ∀ i, 3 ≤ N i) (ρ : Axis d → ℝ) :
    (building h hu hw N).network (station h hu hw N)
      (routes h hu hw N) (assign h hu hw N) δ (phaseAt h hu hw N ρ) =
    chargeShift h hu hw hN • 1 + ∑ v, contribution h hu hw hN ρ v := by
  rw [(building h hu hw N).network_sum (hd ρ) (parcel_unique h hu hw hN)
    (fun v => (stations h hu hw hN v).1) (fun v => (stations h hu hw hN v).2)
    (fun _ ha hb => parcel_all hN (is_mobile _ _ _ _ ha) (is_mobile _ _ _ _ hb))
    (active_aligned h hu hw hN) (table_nonzero h hu hw hN)]
  refine congrArg ((chargeShift h hu hw hN • (1 : Mat (building h hu hw N).Config)) + ·) ?_
  refine sum_congr rfl ?_
  intro v _
  rw [contribution,phaseAt,(stations h hu hw hN v).1,(stations h hu hw hN v).2]

end Atlas

end Exciton
