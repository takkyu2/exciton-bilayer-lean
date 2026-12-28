module

public import Exciton.ReadSmall

/-! Uniform deletion estimates on the complex angular strip and a central arc of number phases. -/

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
variable {a : ℝ}
open Knots
variable {A L : Finset (Point N)} {η : ℝ}
open Reservoir
variable {t₁ C₁ : ℝ}

structure Calibrated (d : Bool) (s r : ℕ) [NeZero s] [NeZero r] {U w : ℝ}
    (hu : 0 < U) (hw : 0 < w) (a F C ε η : ℝ) : Prop where
  time : 0 < a
  field : (motif d).Field s r hw hu a F ε
  rates : (motif d).Coefficients s r hw hu a F
  offset : 1 ≤ tiltIndex hu hw d s r a F
  region : Period (spineLaw hu hw d s r a) (bankLaw d s r a) (a*F) C ε
  error : Tight s a C ε η

def activeSet (a F : ℝ) (n : ℕ) :=
  let κ := (motif d).transverse s r hw hu a F
  let v := tiltIndex hu hw d s r a F
  let H := drivenHeat (N:=N) h hu hw a F
  unitize (blemish h hu hw ρ H κ B t₀ θ l₀ a v n) (lead H κ B t₀ θ v)

include hN in
theorem knot (hC : Calibrated d s r hu hw a F C₁ ε η)
    (ht : withinArc d s r a F C₁ t₁) (hl : Whole l₀)
    (hz : ∀ o, |(θ (spineId s r o)).im| ≤ 1) (hB : clear B) :
    ∀ᶠ n in atTop, Knots.Local adjacent (activeSet h hu hw ρ B t₁ θ l₀ a F n) 6 η := by
  let κ := (motif d).transverse s r hw hu a F
  let v := tiltIndex hu hw d s r a F
  let H := drivenHeat (N:=N) h hu hw a F
  filter_upwards [actual_clock h hu hw hN ρ B θ l₀ hC.time.le hC.field hC.error.err
    hC.rates hC.offset hl hz] with n hn
  apply scale_local (active_lead h hu hw κ B θ hC.time hC.region ht hC.error.safe hz hB v)
    (small_ratio h hu hw κ B θ hC.time hC.region ht hC.error hz hB v) _ (hn t₁).2 _
    _ adjacent_card hC.error.scale hC.error.tiny
  · intro o
    exact mul_nonneg (penalty_nn H B hC.error.err o) (Real.exp_pos _).le
  · exact empty_weight ..
  · exact fun hd hs => blemish_independent h hu hw hN ρ H κ B t₁ θ l₀ a v n hd (clear_ears hd hs n)

end Atlas

end Exciton
