module

public import Exciton.ShoreSum

/-! Taking the clock limit recovers the entire microscopic two-number source on model G. -/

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
namespace Scene
variable {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
variable (D : Scene h hu hw N)

def fugacity := (D.a*D.F:ℝ) + readShift d s r D.a D.F D.z
def exactRead (m : ℕ) :=
  readSource h hu hw D.ρ D.β D.v D.width m (D.θ ∘ spineId s r) D.C D.fugacity D.ψ

def sourceWeight (hN : ∀ i, 3 ≤ N i) (m : ℕ) :=
  Complex.exp (-D.fugacity * magnetization s r N m) *
    Complex.exp (baseline h hu hw hN D.a : ℂ)

theorem read_decomposition (hN : ∀ i, 3 ≤ N i) (hd : SignsAt h hu hw N D.δ)
    (ha : D.β*D.v^2 = D.a*U) (hk : D.width ≠ 0) (m : ℕ) :
    D.exactRead m = D.sourceWeight hN m * ∑ I : Finset (BayPair h hu hw N),
      ∑ R ∈ ((footprint (station h hu hw N) I)ᶜ).powerset,
        gasTerm h hu hw D.ρ D.δ D.β D.v D.a D.width D.bias D.bias
          (jointRead h hu hw D.width D.C D.clock D.ψ D.θ) I R := by
  have he : D.clock * Complex.I = readShift d s r D.a D.F D.z := to_source ..
  have h₁ : D.fugacity/2 + D.ψ*Complex.I = D.bias + firstBias D.clock D.ψ := by
    rw [firstBias,he,bias,fugacity]
    ring
  have h₂ : D.fugacity/2 - D.ψ*Complex.I = D.bias + secondBias D.clock D.ψ := by
    rw [secondBias,he,bias,fugacity]
    ring
  rw [exactRead,readSource,h₁,h₂,sourceWeight,mul_assoc,
    ← trace_board h hu hw hN D.ρ hd ha hk
      (cut_transfer h hu hw D.width D.C D.clock D.ψ D.θ)]
  unfold sourceTrace
  rw [(building h hu hw N).source_rotate]

theorem board_limit (hN : ∀ i, 3 ≤ N i) (hd : SignsAt h hu hw N D.δ)
    (ha : D.β*D.v^2 = D.a*U) (hk : D.width ≠ 0) (hl : Whole D.order) (m : ℕ) :
    Tendsto (fun n => D.sourceWeight hN m * D.board n) atTop (𝓝 (D.exactRead m)) := by
  rw [D.read_decomposition hN hd ha hk]
  exact Tendsto.const_mul _ (tendsto_finsetSum _ fun I _ => tendsto_finsetSum _ fun R _ =>
    D.subtotal_limit hd hl I R)

end Scene

end Atlas

end Exciton
