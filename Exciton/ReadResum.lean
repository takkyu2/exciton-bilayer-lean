module

public import Exciton.ReadActual

/-! Exact resummation of the physical exchange gas with a twisted cosine and controlled local corrections. -/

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

def excessTerm (a v : ℝ) (n : ℕ) :=
  polynomial (lead D κ B t₀ θ v) (blemish h hu hw ρ D κ B t₀ θ l₀ a v n)

include hN in
theorem cosine_limit {a F : ℝ} (ha : 0 ≤ a)
    (hF : (motif d).Field s r hw hu a F ε) (he : 0 ≤ ε)
    (hf : (motif d).Coefficients s r hw hu a F)
    (hv : 1 ≤ tiltIndex hu hw d s r a F)
    (hl : Whole l₀) (hz : ∀ o, |(θ (spineId s r o)).im| ≤ 1)
    (q : ℝ) (t : ℂ) :
    let κ := (motif d).transverse s r hw hu a F
    let v := tiltIndex hu hw d s r a F
    let H := driver (N:=N) h hu hw a (a*F:ℝ)
    let β := blockGas (N:=N) h hu hw ρ a κ (a*F:ℝ)
    Tendsto (fun n => Complex.exp (-(q*t*Complex.I)) *
      (excessTerm h hu hw ρ H κ B t θ l₀ a v n * fromBank H t)) atTop
      (𝓝 (matrixSample loadAt (reader κ) q t θ
          (tensor (observe s r κ B) * exp β) /
        Complex.exp (landscape h hu hw ρ κ θ a v))) := by
  intro κ v H β
  have hh := (gas_limit h hu hw ρ κ B t θ l₀ a q (a*F:ℝ) hl).div
    (ideal_converges h hu hw hN ρ κ θ a v) (Complex.exp_ne_zero _)
  refine hh.congr' ?_
  filter_upwards [complex_clock h hu hw hN ρ B θ l₀ ha hF he hf hv hl hz,
    (ideal_converges h hu hw hN ρ κ θ a v).eventually_ne (Complex.exp_ne_zero _)] with n hn hn'
  have eq : boardSum h hu hw ρ H κ B t θ l₀ a n =
      idealClock h hu hw ρ κ θ a v n * excessTerm h hu hw ρ H κ B t θ l₀ a v n := (hn t).1
  change Complex.exp _ * (boardSum h hu hw ρ H κ B t θ l₀ a n * fromBank H t) / _ = _
  rw [eq,div_eq_iff hn']
  ring

end Atlas

end Exciton
