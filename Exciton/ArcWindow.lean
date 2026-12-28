module

public import Exciton.ArcSeries

/-! A mixed finite and continuous Fourier formula for the microscopic canonical sample. -/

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

open Layout Thermal Ribbon Expansion Glide
variable {θ : Point N → ℂ} {L n₀ m₀ : ℕ}
    {C : Point N → Option Letter} {β τ₀ a W T c γ : ℝ} {D₀ b₀ z : ℂ}

def windowed (β v κ : ℝ) (m : ℕ) (θ : Point N → ℂ) (C : Point N → Option Letter)
    (W : ℝ) (z D : ℂ) {n : ℕ} (j : Fin n) (t : ℂ) :=
  readSource h hu hw ρ β v κ m θ C (z+t/W) (mesh n j) / D

theorem windowed_smooth (β v κ : ℝ) (m : ℕ) (θ : Point N → ℂ) (C : Point N → Option Letter)
    (W : ℝ) (z D : ℂ) (j : Fin n₀) :
    Differentiable ℂ (windowed h hu hw ρ β v κ m θ C W z D j) := by
  unfold windowed
  simp only [read_tag,tagged_eq]
  exact (tag_diff _ _ _ _ _).div_const _

theorem window_extract (hn : Fintype.card (Sites s r N) < n₀) (hW : 1 ≤ W)
    (β v κ : ℝ) (m : ℕ) (θ : Point N → ℂ) (C : Point N → Option Letter) (z D : ℂ) :
    averageArc (windowed h hu hw ρ β v κ m θ C W z D (n:=n₀)) W =
      ((n₀:ℂ)*breadth W)*microSector h hu hw ρ β v κ m θ C / D := by
  let V := bundle (assign h hu hw N) (routes h hu hw N) (cellAngle h hu hw N ρ)
  let H := exp ((building h hu hw N).thermal V β v)
  let M := reading h hu hw κ θ C
  have hh := balanced_arc hn hW (H*M) m z
  have he : Commute H (sectionAt (Sites s r N) m m) :=
    ((building h hu hw N).thermal_keep (assign h hu hw N) (routes h hu hw N)
      (cellAngle h hu hw N ρ) β v m).exp_left
  rw [Matrix.trace_mul_comm (H*M),← Matrix.mul_assoc,← he.eq] at hh
  unfold windowed
  simp only [averageArc,read_tag,tagged_eq,arc_price,← sum_div]
  exact congrArg (· / D) hh

end Atlas

end Exciton
