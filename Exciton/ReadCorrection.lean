module

public import Exciton.ReadCosine

/-! Exact finite-clock expansion with a multiplicative correction controlled on arbitrary sets of tree registers. -/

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

def blemish (a v₂ : ℝ) (n : ℕ) :=
  Census.weight (ear (N:=N) n) (factorAt (fee h hu hw ρ κ a) n)
    (fun o p => display κ θ v₂ o p.2) (fun S => mismatch D κ B t₀ θ l₀ S v₂)

include hN in
theorem blemish_independent (a v₂ : ℝ) (n : ℕ) {A L : Finset (Point N)} (hd : Disjoint A L)
    (hc : Disjoint (nearby (ear n) A) (nearby (ear n) L)) :
    blemish h hu hw ρ D κ B t₀ θ l₀ a v₂ n (A ∪ L) =
      blemish h hu hw ρ D κ B t₀ θ l₀ a v₂ n A * blemish h hu hw ρ D κ B t₀ θ l₀ a v₂ n L :=
  Census.weight_mul (supported_read hN D κ B t₀ θ l₀ v₂ n) hd hc

include hN in
theorem correct (t : ℂ) {L a : ℝ} (hL : 0 ≤ L) (hc : ∀ e : Event N, ‖fee h hu hw ρ κ a e‖ ≤ L)
    (hn : 0 < n') (hs : durationFee L n' ≤ 1/2) (hl : Whole l₀)
    (hz : ∀ o, |(θ (spineId s r o)).im| ≤ 1)
    (he : 0 ≤ ε) (hw' : Zone (Fan.count (Arm d) r) v₂ g κ) (hv : 1 ≤ v₂)
    (ha : ∀ o, AccurateAt (D (spineId s r o)) v₂ κ ε) :
    let R := blemish h hu hw ρ D κ B t θ l₀ a v₂ n'
    boardSum h hu hw ρ D κ B t θ l₀ a n' =
      idealClock h hu hw ρ κ θ a v₂ n' * polynomial (lead D κ B t θ v₂) R ∧
    ∀ A, ‖R A‖ ≤ ∏ o ∈ A, (penalty D B ε o * ‖numberTag loadAt t (spineId s r o)‖ * Real.exp (4 * volumeFee L)) := by
  have hh := read_major hN D κ B θ l₀ t hc hn hl hz he hw' hv ha
  exact ⟨Census.expansion (lead D κ B t θ v₂) (supported_read hN D κ B t θ l₀ v₂ n')
    (fun S => measured D κ B t θ l₀ S) (fun _ _ => rfl) (hh.not_zero fun _ => hs),
    hh.small (fun _ => hs) (fun o => total_fee o hL hn)⟩

end Atlas

end Exciton
