module

public import Exciton.ReadPlain
public import Exciton.DeskPositive

/-! Strict positivity at all real angular variables before Fourier projection. No positivity hypothesis on the angular reader. -/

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

include hN in
theorem positive_angle (he : ∀ i, Even (side s r i * N i))
    (hC : Calibrated d s r hu hw a F C₁ ε η) (h₀ : 0 ≤ C₁)
    (hr : ∀ i, (θ i).im = 0) :
    0 < angular h hu hw ρ (noneAt N) 0 θ a F := by
  let κ := (motif d).transverse s r hw hu a F
  have hc := positive_kernel h hu hw hN ρ he hC
  have ht : withinArc d s r a F C₁ 0 := by simpa [withinArc] using h₀
  have hh (θ : BlockId s r N → ℂ) (hθ : ∀ i, (θ i).im = 0) :
      matrixSample loadAt (reader κ) 0 0 θ (spinWords h hu hw ρ (noneAt N) a F) ≠ 0 := by
    simpa only [Complex.ofReal_zero,angular,κ] using
      angular_live h hu hw hN ρ (noneAt N) θ hC ht (by simp [hθ]) none_clear
  have hx := sample_pos loadAt (reader κ) (reads κ (Nat.lt_succ_self _))
    (continuous_reader κ) (real_reader κ) hc.isHermitian (Complex.pos_iff.mp hc.trace_pos).1
    (Nat.succ_pos _) hh hr
  exact Complex.pos_iff.mpr ⟨hx,(sample_real loadAt (reader κ) (real_reader κ) hr hc.isHermitian).symm⟩

end Atlas

end Exciton
