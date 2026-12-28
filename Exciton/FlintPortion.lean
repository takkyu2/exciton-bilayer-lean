module

public import Exciton.FlintJoint

/-! Covariance of a complete microscopic marked history at finite time discretization. -/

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

open Census Fragments
variable (a) (D)

theorem portion (hN : ∀ i, 3 ≤ N i) (hd : SignsAt h hu hw N D.δ) (hl : Whole D.order)
    (hb : D.C = noneAt N) (hg : chart (side s r) D.ρ a
      (touches h hu hw (markedCells h hu hw I R))) (S : Finset (Beats (Event N) n)) :
    (off a D).portion I R S =
      (∏ o ∈ touches h hu hw (markedCells h hu hw I R), checkAt a S o) * D.portion I R S := by
  let Q := markedCells h hu hw I R
  let B := touches h hu hw Q
  let G := station h hu hw N
  let L := building h hu hw N
  let g := routes h hu hw N
  let f := assign h hu hw N
  have hs (j) (hj : j ∈ I) : ∀ p ∈ G.ends j, p.2 ∈ B := fun p hp =>
    in_touches h hu hw Q (on_board.mp ((marks_cover h hu hw I R).1
      (mem_biUnion.mpr ⟨j,hj,hp⟩)))
  have h₀ := hd 0
  obtain ⟨h₁,h₂⟩ := phase_zero (N:=N) h hu hw
  rw [h₁,h₂] at h₀
  have hh := Flint.patch L (lifts a) (basis h hu hw N) (rounds_full hl n)
    (steps (N:=N) h hu hw) (hd D.ρ) h₀ (F:=I)
    (fun j hj => hg.contact hN (hs j hj _ (by simp [G,Links.ends])))
    (fun j hj => hg.bond hN (hs j hj)) (edge a D hb Q) (in_body a D hg hN I)
    (clock a h hu hw hN D.width B S) D.β D.v (fullCells s r Q) R (fun _ => Clockwork.stride (Event N) n)
  have hc : (∏ o ∈ B, checkAt a S o) = ∏ p ∈ S, ∏ o ∈ B, phaseAtCell a p.2 o := prod_comm
  dsimp only [Scene.portion,patchRun]
  rw [show (off a D).ρ = 0 by rfl,h₁,hc,mul_left_comm (∏ p ∈ S, ∏ o ∈ B, phaseAtCell a p.2 o)]
  exact congrArg (Partitioned.volume Register (registers s r B) * ·) hh

end Rime

end Atlas
end Exciton
