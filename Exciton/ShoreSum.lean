module

public import Exciton.ShoreScene

/-! Exactly the ordinary measured tree and bank traces on the exterior cells. -/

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

theorem outside_eq (hl : Whole D.order) (hn : 0 < n₀) (Q : Finset (Point N))
    (S : Finset (Beats (Event N) n₀)) :
    traceOutside (registers s r Q) D.driverAt D.start D.jump D.order S =
      ∏ o ∈ Qᶜ, D.exterior S o := by
  rw [traceOutside,← register_compl,register_prod]
  refine prod_congr rfl fun o _ => congrArg₂ (· * ·) rfl ?_
  exact prod_congr rfl fun i _ =>
    bank_reading D.driverAt D.width D.C D.clock D.θ D.order S hl hn o i

theorem sum_eq (hl : Whole D.order) (hn : 0 < n₀) (I : Finset (BayPair h hu hw N))
    (R : Finset (Place s r N)) :
    let Q := markedCells h hu hw I R
    D.subtotal I R n₀ =
      (building h hu hw N).patchSeries (station h hu hw N)
        (bundle (assign h hu hw N) (routes h hu hw N) (cellAngle h hu hw N D.ρ))
        D.β D.v (fullCells s r Q) I R (registers s r (touches h hu hw Q))
        (D.edge Q) (D.replacement I Q) D.driverAt D.start D.jump D.fees D.order n₀ := by
  intro Q
  unfold subtotal patchSeries
  simp only [D.outside_eq hl hn]
  rfl

theorem subtotal_limit (hd : SignsAt h hu hw N D.δ) (hl : Whole D.order)
    (I : Finset (BayPair h hu hw N)) (R : Finset (Place s r N)) :
    Tendsto (D.subtotal I R) atTop
      (𝓝 (gasTerm h hu hw D.ρ D.δ D.β D.v D.a D.width D.bias D.bias
        (jointRead h hu hw D.width D.C D.clock D.ψ D.θ) I R)) := by
  let Q := markedCells h hu hw I R
  have hs := marks_cover h hu hw I R
  have hv := (building h hu hw N).patch_series_limit
    (Tile.external (plan h hu hw d) N).directs (hd D.ρ) hs.1 hs.2
    (edge_based h hu hw D.width D.C D.clock D.ψ D.θ Q)
    (revise_local h hu hw D.ρ D.δ (D.β*D.v^2) I Q D.bias D.bias)
    D.driverAt D.start D.jump D.fees hl D.β D.v
  refine Tendsto.congr' ((eventually_gt_atTop (0:ℕ)).mono fun n hn => (D.sum_eq hl hn I R).symm) ?_
  unfold gasTerm
  dsimp only
  rw [edge_split,show D.bias+D.bias = (D.a*D.F:ℝ) by unfold bias; ring]
  exact hv

end Scene

end Atlas

end Exciton
