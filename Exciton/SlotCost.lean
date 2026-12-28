module

public import Exciton.SlotNormal

/-! The canonical partition function of the explicit tilted letter generator. The extracted factor is real, positive, and independent of the twist. -/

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

def magnetization (s r : ℕ) (N : Axis d → ℕ) [∀ i, NeZero (N i)] (m : ℕ) :=
  (m:ℝ) - Fintype.card (Sites s r N)/2

def blockZ (N : Axis d → ℕ) [∀ i, NeZero (N i)] (a κ F : ℝ) (m : ℕ) :=
  (fixedTrace boardCharge (magnetization s r N m)
    (exp (blockGas (N:=N) h hu hw ρ a κ ((a*F:ℝ):ℂ)))).re

theorem block_eq {δ : BayPair h hu hw N → ℝ} (hd : SignsAt h hu hw N δ)
    (he : ∀ i, Even (side s r i * N i)) (a F : ℝ) (hk : κ ≠ 0) (m : ℕ) :
    (building h hu hw N).spinZ m ((building h hu hw N).network (station h hu hw N)
      (routes h hu hw N) (assign h hu hw N) δ (phaseAt h hu hw N ρ)) (a*U) =
    Real.exp (baseline h hu hw hN a - a*F*magnetization s r N m) *
      blockZ h hu hw ρ N a κ F m := by
  rw [fixed_number h hu hw hN ρ hd,← neg_mul,trace_exact h hu hw hN ρ he a hk ((a*F:ℝ):ℂ),
    ← Complex.ofReal_mul,← Complex.ofReal_sub,← Complex.ofReal_exp,Complex.re_ofReal_mul]
  rfl

end Atlas

end Exciton
