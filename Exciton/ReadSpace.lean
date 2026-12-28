module

public import Exciton.DeskReality
public import Exciton.ReadPositive

/-! The charge filters in the angular representation are real even after moving the number contour. -/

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
variable {ω b₀ b₁ δ y : ℝ}
variable {z : ℂ} {K : ℝ}

def angularMeter (κ : ℝ) := tensor (fun i => reader κ i (θ i))

theorem meter_real (κ : ℝ) (hr : ∀ i, (θ i).im = 0) :
    (angularMeter θ κ).IsHermitian := by
  rw [IsHermitian,angularMeter,tensor_adj]
  simp only [(real_reader κ _ _ (hr _)).eq]

include hN in
theorem block_conserves (he : ∀ i, Even (side s r i * N i)) (a : ℝ) (hk : κ ≠ 0) (t : ℂ) :
    Conserves boardCharge (blockGas (N:=N) h hu hw ρ a κ t) := by
  have hg := tilted_matrix h hu hw hN ρ a t
  rw [remove_price h hu hw hN ρ a hk] at hg
  intro σ τ hs
  by_contra hx
  have hq : σ ≠ τ := by rintro rfl; contradiction
  have hv : spinBoard h hu hw hN ρ σ τ = 0 := by
    by_contra hp
    exact hx (preserves_charge h hu hw hN ρ he _ _ hp)
  have hh := congrFun (congrFun hg σ) τ
  simp [Matrix.add_apply,Matrix.smul_apply,hv,Desk.field,hq] at hh
  exact hs hh.symm

def scan (a F : ℝ) :=
  angularMeter θ ((motif d).transverse s r hw hu a F) * spinWords h hu hw ρ B a F

def sector (a F : ℝ) (p : ℕ) :=
  fixedTrace boardCharge (magnetization s r N p) (scan h hu hw ρ B θ a F)

include hN in
theorem sector_real (he : ∀ i, Even (side s r i * N i))
    (hC : Calibrated d s r hu hw a F C₁ ε η) (hr : ∀ i, (θ i).im = 0) (p : ℕ) :
    (sector h hu hw ρ (noneAt N) θ a F p).im = 0 := by
  have hk := hC.field.1.scale.ne'
  rw [sector,scan,blank_spin]
  exact fixed_real (block_conserves h hu hw hN ρ _ he a hk _)
    (block_self h hu hw hN ρ _ he a F hk) (meter_real θ _ hr) _

end Atlas

end Exciton
