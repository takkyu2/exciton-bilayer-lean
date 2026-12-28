module

public import Exciton.ReadCorrection
public import Exciton.ReadFee

/-! Finite-time expansion specialized to the exchange parameters determined by the physical trees. -/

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


open Clockwork
variable {n' m' : ℕ} {l₀ : List (Event N)} {θ : BlockId s r N → ℂ}

variable (D : ∀ i : BlockId s r N, Mat (Register i)) (κ : ℝ) (B : Point N → Option Letter)
  (t₀ : ℂ) (θ : BlockId s r N → ℂ) (l₀ : List (Event N)) (S : Finset (Beats (Event N) n'))
variable {v₂ g ε : ℝ}
open Census

open Filter Topology

def tiltIndex (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] (a F : ℝ) :=
  Coupled.center a U ((motif d).coreRate s r hw hu) F

include hN in
theorem complex_clock {a F : ℝ} (ha : 0 ≤ a)
    (hF : (motif d).Field s r hw hu a F ε) (he : 0 ≤ ε)
    (hf : (motif d).Coefficients s r hw hu a F)
    (hv : 1 ≤ tiltIndex hu hw d s r a F)
    (hl : Whole l₀) (hz : ∀ o, |(θ (spineId s r o)).im| ≤ 1) :
    let κ := (motif d).transverse s r hw hu a F
    let v := tiltIndex hu hw d s r a F
    let H := driver (N:=N) h hu hw a (a*F:ℝ)
    ∀ᶠ n in atTop, ∀ t : ℂ,
      let R := blemish h hu hw ρ H κ B t θ l₀ a v n
      boardSum h hu hw ρ H κ B t θ l₀ a n =
        idealClock h hu hw ρ κ θ a v n * polynomial (lead H κ B t θ v) R ∧
      ∀ A, ‖R A‖ ≤ ∏ o ∈ A, (penalty H B ε o * ‖numberTag loadAt t (spineId s r o)‖ * Real.exp (4 * volumeFee (1024*a/s))) := by
  intro κ v H
  filter_upwards [late_fee (1024*a/s)] with n hn
  intro t
  refine correct h hu hw hN ρ H κ B θ l₀ t (by positivity) (fee_bound h hu hw ρ hf ha)
    hn.1 hn.2 hl hz he hF.1 hv ?_
  intro o
  unfold H
  rw [tree_driver]
  exact hF.2

include hN in
theorem actual_clock {a F : ℝ} (ha : 0 ≤ a)
    (hF : (motif d).Field s r hw hu a F ε) (he : 0 ≤ ε)
    (hf : (motif d).Coefficients s r hw hu a F)
    (hv : 1 ≤ tiltIndex hu hw d s r a F)
    (hl : Whole l₀) (hz : ∀ o, |(θ (spineId s r o)).im| ≤ 1) :
    let κ := (motif d).transverse s r hw hu a F
    let v := tiltIndex hu hw d s r a F
    let H := driver (N:=N) h hu hw a (a*F:ℝ)
    ∀ᶠ n in atTop, ∀ t : ℝ,
      let R := blemish h hu hw ρ H κ B t θ l₀ a v n
      boardSum h hu hw ρ H κ B t θ l₀ a n =
        idealClock h hu hw ρ κ θ a v n * polynomial (lead H κ B t θ v) R ∧
      ∀ A, ‖R A‖ ≤ ∏ o ∈ A, (penalty H B ε o * Real.exp (4 * volumeFee (1024*a/s))) := by
  intro κ v H
  filter_upwards [complex_clock h hu hw hN ρ B θ l₀ ha hF he hf hv hl hz] with n hn
  intro t
  simpa only [tag_size,mul_one] using hn (t:ℂ)

end Atlas

end Exciton
