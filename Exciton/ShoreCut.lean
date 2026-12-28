module

public import Exciton.CoastRegisters
public import Exciton.ScreenNumber
public import Exciton.ReadStream

/-! A single product observation and two physical number tags at the initial time. -/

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
variable {δ : BayPair h hu hw N → ℝ} {z z' : ℂ} {β τ₀ a : ℝ}
  {S R : Finset (Place s r N)} {I : Finset (BayPair h hu hw N)}
  {M : Mat (Fock (Sites s r N))} {J : Mat (Fock (Sites s r N) × Board s r N)}

open Partitioned Clockwork Filter Topology
variable {Q Q' B B' : Finset (Point N)} {n₀ : ℕ} {l₀ : List (Event N)}
    {θ : Point N → ℂ} {C : Point N → Option Letter}
variable {θ₀ : BlockId s r N → ℂ} {t₀ ψ : ℂ}

def firstBias (t ψ : ℂ) := t*Complex.I/2 + ψ*Complex.I
def secondBias (t ψ : ℂ) := t*Complex.I/2 - ψ*Complex.I

theorem add_bias (t ψ : ℂ) : firstBias t ψ + secondBias t ψ = t * Complex.I := by
  unfold firstBias secondBias; ring

def initialRead (κ : ℝ) (C : Point N → Option Letter) (t : ℂ)
    (θ : BlockId s r N → ℂ) (i : BlockId s r N) :=
  cutTag loadAt (reader κ) t θ i * observe s r κ C i

def innerRead (κ : ℝ) (C : Point N → Option Letter) (t ψ : ℂ)
    (θ : BlockId s r N → ℂ) (Q : Finset (Point N)) :=
  exp ((building h hu hw N).subSource (fullCells s r Q) (firstBias t ψ) (secondBias t ψ)) *
    (reports_lens h hu hw κ (θ ∘ spineId s r)).collect Q *
    (reports_letters h hu hw κ C).collect Q

theorem inner_read_based (κ : ℝ) (C : Point N → Option Letter) (t ψ : ℂ)
    (θ : BlockId s r N → ℂ) (Q : Finset (Point N)) :
    Based (building h hu hw N).label (fullCells s r Q) (innerRead h hu hw κ C t ψ θ Q) :=
  (((building h hu hw N).source_based _ _ _).heat.times
    ((reports_lens h hu hw κ (θ ∘ spineId s r)).collect_based Q)).times
      ((reports_letters h hu hw κ C).collect_based Q)

theorem cut_slice (κ : ℝ) (C : Point N → Option Letter) (t : ℂ)
    (θ : BlockId s r N → ℂ) (Q : Finset (Point N)) :
    Partitioned.slice (registers s r Q) (numberTag loadAt t) *
      tensor (selectedBoard s Q (meterAt r κ (θ ∘ spineId s r))) *
      tensor (selectedBoard s Q (observeAt r κ C)) =
      Partitioned.slice (registers s r Q) (initialRead κ C t θ) := by
  unfold Partitioned.slice
  rw [tensor_mul,tensor_mul]
  apply congrArg tensor
  funext j
  rcases j with o|⟨o,i⟩ <;> by_cases ho : o ∈ Q <;>
    simp [register_mem,registerHome,ho,selectedBoard,initialRead,meterAt,
      observeAt,observe,spineId,cutTag,reader]

end Atlas

end Exciton
