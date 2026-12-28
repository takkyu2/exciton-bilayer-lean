module

public import Exciton.EchoMotion

/-! An exponentially summable mixed energy difference for the exact reduced microscopic trace. -/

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
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b : Bool}

variable {a a' : Arm d} {k k' : Fin (len s r)} {j₀ j₁ : Fin (2*r)}
  {t v : ℤ} {x y : Wood d s r}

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

namespace Tide
open Glide Reservoir
variable {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
variable (P : Tide h hu hw N)
variable {K ε η γ : ℝ} {θ₀ : Point N → ℂ} {ψ z₀ : ℂ}

variable {φ : Point N → ℂ}

open Knots
variable {i : Point N} {k₀ : ℕ}

variable {j : Point N} {x y x' y' : ℂ}

def reachCost (γ : ℝ) (d : ℕ) := 20*γ*fade (d-2)

def action (hN : ∀ i, 3 ≤ N i) (θ : Point N → ℂ) (C : Point N → Option Letter)
    (ψ z : ℂ) := Real.log ‖P.curve hN θ C ψ z‖

namespace Settings
variable {P : Tide h hu hw N} (q : P.Settings K ε η γ)
include q
include hN

theorem square (hr : ∀ t, (θ t).im = 0) (hc : clear C)
    (hp : phaseRoom ψ) (hz : ‖z₀‖ ≤ 2)
    (i j : Point N) (hx : x ∈ Knots.inner) (hy : y ∈ Knots.inner) :
    ‖crossTerm (P.response hN θ C ψ z₀ i j) x y - 1‖ ≤ reachCost γ (distance i j) := by
  by_cases hd : 2 ≤ distance i j
  · have hg : (distance i j - 2)+1 < distance i j := by omega
    have ht := q.buffered hN (k₀:=distance i j - 2) (varied_local i j hr hc Knots.origin hx hy)
      (varied_local i j hr hc Knots.origin hx Knots.origin) (varied_disk (i:=i) (j:=j) (k₀:=distance i j - 2) hr hc Knots.origin hy Knots.origin hg)
      (varied_disk (i:=i) (j:=j) (k₀:=distance i j - 2) hr hc hx hy Knots.origin hg) hp hz
    simpa only [Data.traceRatio,varied,crossTerm,response,reachCost] using ht
  have ht := compare_near (q.at_one hN (varied_local i j hr hc Knots.origin hx hy) hp hz)
    (q.at_one hN (varied_local i j hr hc Knots.origin hx Knots.origin) hp hz) (by linarith [q.upper])
  simp only [Data.traceRatio,varied] at ht
  rw [crossTerm]
  simp only [response]
  refine ht.trans ?_
  rw [reachCost,show distance i j - 2 = 0 by omega,fade,pow_zero]
  linarith [q.pos]

theorem mixed (hr : ∀ t, (θ t).im = 0) (hc : clear C)
    (hp : phaseRoom ψ) (hz : ‖z₀‖ ≤ 2)
    (i j : Point N) (hx : x ∈ Knots.inner) (hy : y ∈ Knots.inner) :
    |(P.action hN (motion θ i j x y) C ψ z₀ - P.action hN (motion θ i j 0 y) C ψ z₀) -
      (P.action hN (motion θ i j x 0) C ψ z₀ - P.action hN (motion θ i j 0 0) C ψ z₀)| ≤
      8 * reachCost γ (distance i j) * ‖x‖ * ‖y‖ := by
  refine log_crossed (f:=P.response hN θ C ψ z₀ i j) ?_ ?_ ?_
    (fun _ hu _ hv => q.square hN hr hc hp hz i j hu hv) ?_ hx hy
  · intro t ht
    refine q.analytic_line hN (f:=fun z => motion θ i j z t) ?_
      (fun _ hu => motion_strip hr i j hu ht) hc hp hz
    intro o
    unfold motion
    split <;> fun_prop
  · intro t ht
    refine q.analytic_line hN (f:=fun z => motion θ i j t z) ?_
      (fun _ hu => motion_strip hr i j ht hu) hc hp hz
    intro o
    unfold motion
    split <;> split <;> fun_prop
  · exact fun _ hu _ hv => q.curve_ne hN (motion_strip hr i j hu hv) hc hp hz
  exact (mul_le_mul_of_nonneg_left (fade_le _) (by linarith [q.pos] : 0 ≤ 20*γ)).trans
    (by linarith [q.upper])

end Settings

end Tide

end Atlas

end Exciton
