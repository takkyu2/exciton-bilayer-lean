module

public import Exciton.ShoreEdge

/-! Multiplicativity of a microscopic weight for a fixed common clock history. -/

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

open Coupled
variable {i₃ i₄ : Rack d s r} {σ τ : Board s r N}

variable (h : Wide s r) (hu : 0 < U) (hw : 0 < w)

open Desk
variable (hN : ∀ i, 3 ≤ N i) (ρ : Axis d → ℝ)

variable {a₄ F : ℝ} {ζ : ℂ}

open scoped Kronecker ComplexConjugate ComplexOrder
variable {κ : ℝ}

open Layout Thermal Ribbon Expansion
variable {δ : BayPair h hu hw N → ℝ} {z z' : ℂ} {β τ₀ a : ℝ}
  {S R : Finset (Place s r N)} {I : Finset (BayPair h hu hw N)}
  {M : Mat (Fock (Sites s r N))} {J : Mat (Fock (Sites s r N) × Board s r N)}

open Partitioned Clockwork Filter Topology
variable {Q Q' B B' : Finset (Point N)} {n₀ : ℕ} {l₀ : List (Event N)}
    {θ : Point N → ℂ} {C : Point N → Option Letter}
namespace Scene
variable {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
variable (D : Scene h hu hw N)

set_option maxHeartbeats 1700000 in
theorem portion_union (hd : SignsAt h hu hw N D.δ)
    {I I' : Finset (BayPair h hu hw N)} {R R' : Finset (Place s r N)}
    (hq : Disjoint (touches h hu hw (markedCells h hu hw I R))
      (touches h hu hw (markedCells h hu hw I' R')))
    (S : Finset (Beats (Event N) n₀)) :
    D.portion (I ∪ I') (R ∪ R') S = D.portion I R S * D.portion I' R' S := by
  let Q := markedCells h hu hw I R
  let Q' := markedCells h hu hw I' R'
  have hs := full_apart (s:=s) (r:=r) (touched_apart h hu hw hq)
  have hm := marks_cover h hu hw I R
  have hm' := marks_cover h hu hw I' R'
  have hj : D.edge (Q ∪ Q') = D.edge Q * D.edge Q' :=
    edge_union h hu hw hq _ _ _ _ _
  have he : D.replacement (I ∪ I') (Q ∪ Q') = D.replacement I Q + D.replacement I' Q' := by
    rw [replacement,revise,full_union]
    exact (building h hu hw N).amendments_union _ hs (incident_apart h hu hw hq)
      hm.1 hm'.1 _ _ _ _ _ _ _
  have hk (I : Finset (BayPair h hu hw N)) (Q : Finset (Point N)) :
      Tied (building h hu hw N).label (fullCells s r Q) Register
        (registers s r (touches h hu hw Q)) (D.replacement I Q) :=
    revise_local h hu hw D.ρ D.δ _ _ _ _ _
  have hp (Q : Finset (Point N)) : Tied (building h hu hw N).label (fullCells s r Q)
      Register (registers s r (touches h hu hw Q)) (D.edge Q) := edge_based h hu hw _ _ _ _ _ _
  dsimp only [portion]
  rw [marks_union,hj,he,full_union,touches_union,register_union]
  exact (building h hu hw N).run_union (Tile.external (plan h hu hw d) N).directs
    (hd D.ρ) hs (register_apart hq) hm.1 hm'.1 hm.2 hm'.2
    (hp Q) (hk I Q) (hp Q') (hk I' Q') _ _ _ _ _ _

end Scene

end Atlas

end Exciton
