module

public import Exciton.ReadBound

/-! Angular samples of the actual tree and tray gas, including product observations. -/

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
open Filter Topology

def fee (a : ℝ) (e : Event N) := multiplier h hu hw ρ a κ e.2.1 e.2.2

def boardSum (a : ℝ) (n : ℕ) :=
  ∑ S : Finset (Beats (Event N) n), bill (fee h hu hw ρ κ a) S *
    ∏ o, measured D κ B t₀ θ l₀ S o

def fromBank := ∏ i : Point N × Rack d s r, bareRead D t₀ (bankId i.1 i.2)

theorem board_sum_eq (a : ℝ) (hl : Whole l₀) (hn : 0 < n') :
    boardSum h hu hw ρ D κ B t₀ θ l₀ a n' * fromBank D t₀ =
    summed D (shoot s r κ) (fee h hu hw ρ κ a)
      loadAt (reader κ) t₀ θ (observe s r κ B) l₀ n' := by
  rw [boardSum,sum_mul,summed]
  refine sum_congr rfl fun S _ => ?_
  rw [joint_reading D κ B t₀ θ l₀ S hl hn,mul_assoc]
  rfl

theorem gas_limit (a : ℝ) (q : ℝ) (z : ℂ) (hl : Whole l₀) :
    let H := driver (N:=N) h hu hw a z
    Tendsto (fun n => Complex.exp (-(q*t₀*Complex.I)) *
      (boardSum h hu hw ρ H κ B t₀ θ l₀ a n * fromBank H t₀)) atTop
    (𝓝 (matrixSample loadAt (reader κ) q t₀ θ
      (tensor (observe s r κ B) * exp (blockGas (N:=N) h hu hw ρ a κ z)))) := by
  intro H
  have hv := sample_limit H (shoot s r κ) (fee h hu hw ρ κ a)
    loadAt (reader κ) q t₀ θ (observe s r κ B) hl
  refine hv.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [board_sum_eq h hu hw ρ H κ B t₀ θ l₀ a hl hn]

end Atlas

end Exciton
