module

public import Exciton.ShorePrice

/-! Each selected contact or excited island gives a small factor before the clock sum. -/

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

theorem portion_bound (hN : ∀ i, 3 ≤ N i) (hd : SignsAt h hu hw N D.δ)
    (hl : Whole D.order) {g x C ε : ℝ}
    (hz : Zone (Fan.count (Arm d) r) D.center g D.width)
    (hc : D.controlled x C ε) (hn : 0 < n₀)
    (I : Finset (BayPair h hu hw N)) (R : Finset (Place s r N))
    (S : Finset (Beats (Event N) n₀)) :
    let Q := markedCells h hu hw I R
    ‖D.portion I R S‖ ≤ ε^(I.card+R.card) * D.charge x C Q *
       ∏ o ∈ touches h hu hw Q, ∏ p ∈ S, jumpScale o p.2 := by
  intro Q
  let P := plan h hu hw d
  let B := touches h hu hw Q
  let A := registers s r B
  let k := incidenceBound (side s r (d:=d))
  obtain ⟨hβ,he,hx,ht,hr,hb⟩ := hc
  have hh := (building h hu hw N).patch_run_bound (basis h hu hw N)
    (Tile.external P N).directs (hd D.ρ) (Tile.direct_cap P N)
    (repeat_uniform P.piece Prod.fst (Tile.copies P N)) (by positivity : 0 ≤ (4*(k:ℝ)))
    ((Tile.external P N).scale (Tile.cap P N) (fun _ => by simp [Tile.loose])) hβ
    he hx ht hr (repeat_size P.piece Prod.fst (Tile.copies P N)) hb hl hn (D.interior Q)
    (Partitioned.slice (registers s r (B \ Q)) D.start) D.driverAt D.jump S (fullCells s r Q) I R A
  refine hh.trans ?_
  rw [prod_comm (s:=touches h hu hw Q) (t:=S)]
  have hm := prod_le_prod₀ (s:=S) (fun p _ => norm_nonneg _) (fun p _ => D.jump_le hN hz B p.2)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm ?_) (norm_nonneg _)).trans_eq ?_
  · unfold patchCost; positivity
  change ‖volume Register A‖ * (ε ^ _ * coverPrice (d:=d) (h:=h) (hu:=hu) (hw:=hw) x C ^ _ *
    (‖D.interior Q‖ * ‖Partitioned.slice (registers s r (B \ Q)) D.start‖ *
    Real.exp ‖onsite A D.driverAt‖) * _) = _
  unfold charge
  dsimp only [A,B]
  ring

end Scene

end Atlas

end Exciton
