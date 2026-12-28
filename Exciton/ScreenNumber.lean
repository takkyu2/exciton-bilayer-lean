module

public import Exciton.ScreenExtract

/-! Exact number extraction from the full measured two-species trace for every auxiliary complex tilt. -/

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

open Layout Thermal Ribbon Expansion
variable {θ : BlockId s r N → ℂ} {L : ℕ}
    {C : Point N → Option Letter} {β τ₀ a : ℝ} {M : Mat (Fock (Sites s r N))}
    {H : Mat (Board s r N)} {δ : BayPair h hu hw N → ℝ}

variable {n₀ l₀ p₀ : ℕ}

def readSource (β v κ : ℝ) (m : ℕ) (θ : Point N → ℂ) (C : Point N → Option Letter)
    (z ψ : ℂ) :=
  Complex.exp (-z*magnetization s r N m) * sourceTrace h hu hw ρ β v
    (z/2 + ψ*Complex.I) (z/2 - ψ*Complex.I) (reading h hu hw κ θ C)

theorem read_tag (β v κ : ℝ) (m : ℕ) (θ : Point N → ℂ) (C : Point N → Option Letter)
    (z ψ : ℂ) :
    let V := bundle (assign h hu hw N) (routes h hu hw N) (cellAngle h hu hw N ρ)
    readSource h hu hw ρ β v κ m θ C z ψ =
      (reading h hu hw κ θ C * tagged (Sites s r N) m z ψ *
        exp ((building h hu hw N).thermal V β v)).trace := by
  intro V
  rw [readSource,sourceTrace,tagged,Matrix.mul_smul,Matrix.smul_mul,trace_smul,
    smul_eq_mul,magnetization]
  push_cast
  rfl

theorem read_extract (hn : Fintype.card (Sites s r N) < n₀)
    (hl : Fintype.card (Sites s r N) < l₀) (hm : p₀ < l₀)
    (β v κ : ℝ) (θ : Point N → ℂ) (C : Point N → Option Letter) (z : ℂ) :
    ∑ i : Fin l₀, ∑ j : Fin n₀, readSource h hu hw ρ β v κ p₀ θ C
      (z+mesh l₀ i*Complex.I) (mesh n₀ j) =
      (n₀:ℂ)*l₀ * microSector h hu hw ρ β v κ p₀ θ C := by
  simp only [read_tag,← trace_sum,← Matrix.sum_mul,← Matrix.mul_sum,
    source_extract hn hl hm,Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul]
  rw [microSector,Matrix.trace_mul_comm _ (reading _ _ _ _ _ _),
    Matrix.mul_assoc (reading _ _ _ _ _ _),
    ((building h hu hw N).thermal_keep (assign h hu hw N) (routes h hu hw N)
      (cellAngle h hu hw N ρ) β v p₀).exp_left.eq]

end Atlas

end Exciton
