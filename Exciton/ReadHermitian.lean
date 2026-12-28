module

public import Exciton.ReadStable

/-! Hermiticity of the full exchange generator on even physical tori, at arbitrary real tilt and twist. -/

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

theorem field_real {T : Type} [DecidableEq T] (f : T → ℝ) (a : ℝ) :
    (Desk.field f a).IsHermitian := by
  ext i j
  by_cases he : i=j
  · subst j; simp [Desk.field]
  simp [Desk.field,he,Ne.symm he]

theorem board_self (he : ∀ i, Even (side s r i * N i)) :
    (spinBoard h hu hw hN ρ).IsHermitian := by
  obtain ⟨δ,hd⟩ := sign_choice h hu hw hN he
  have ht := (building h hu hw N).network_self
    (Tile.external (plan h hu hw d) N).directs (hd ρ)
  rw [← network_eq h hu hw hN ρ hd]
  ext i j
  rw [conjTranspose_apply,pull_apply,pull_apply]
  exact congrFun (congrFun ht.eq _) _

include hN in
theorem block_self (he : ∀ i, Even (side s r i * N i)) (a F : ℝ) (hk : κ ≠ 0) :
    (blockGas (N:=N) h hu hw ρ a κ (a*F:ℝ)).IsHermitian := by
  have hh := ((board_self h hu hw hN ρ he).smul
    (by simp [IsSelfAdjoint] : IsSelfAdjoint (-a*U))).add (field_real boardCharge (a*F))
  rw [tilted_matrix h hu hw hN ρ,remove_price h hu hw hN ρ a hk] at hh
  have hb : ((((-a*U:ℝ):ℂ)*chargeShift h hu hw hN) • (1:Mat (Board s r N))).IsHermitian :=
    (isHermitian_one).smul (by simp [IsSelfAdjoint,shift_real h hu hw hN])
  have hc : ((faceShift h hu hw N a:ℂ) • (1:Mat (Board s r N))).IsHermitian :=
    (isHermitian_one).smul (by simp [IsSelfAdjoint])
  simpa only [add_sub_cancel_left] using (hh.sub hb).sub hc

end Atlas

end Exciton
