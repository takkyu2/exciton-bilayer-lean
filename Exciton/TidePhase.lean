module

public import Exciton.TideFrame

/-! A common reference phase cancels between the two microscopic readings. -/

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
  {t v : ℤ} {x y : Wood d s r}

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

namespace Tide
open Glide Reservoir
variable {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
variable (P : Tide h hu hw N)
variable {K ε η γ : ℝ} {θ₀ : Point N → ℂ} {ψ z₀ : ℂ}

def commonPhase (hN : ∀ i, 3 ≤ N i) (θ : Point N → ℂ) :=
  P.basisValue hN θ / P.radius hN θ

def line (hN : ∀ i, 3 ≤ N i) (θ : Point N → ℂ) (C : Point N → Option Letter) (ψ : ℂ) :=
  profile h hu hw P.ρ P.β P.v P.κ₀ P.m θ C P.W (P.a*P.F)
    (P.symbol θ C * P.radius hN θ) ψ

theorem none_line (hN : ∀ i, 3 ≤ N i) (θ : Point N → ℂ) (ψ : ℂ) :
    P.line hN θ (noneAt N) ψ =
      profile h hu hw P.ρ P.β P.v P.κ₀ P.m θ (noneAt N) P.W (P.a*P.F) (P.radius hN θ) ψ := by
  rw [line,symbol,none_label,one_mul]

namespace Settings
variable {P : Tide h hu hw N} (q : P.Settings K ε η γ)
include q

include hN

theorem basic (hz : ∀ o, |(θ₀ o).im| ≤ 1) : P.basisValue hN θ₀ ≠ 0 :=
  (P.atPoint θ₀ (noneAt N) 0 0).reference_ne q.fine.base.time hz none_clear hN P.m

theorem positive (hz : ∀ o, |(θ₀ o).im| ≤ 1) : 0 < P.radius hN θ₀ :=
  Complex.pos_iff.mpr ⟨norm_pos_iff.mpr (q.basic hN hz),rfl⟩

theorem unit (hz : ∀ o, |(θ₀ o).im| ≤ 1) : ‖P.commonPhase hN θ₀‖ = 1 := by
  rw [commonPhase,radius,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr (q.basic hN hz))]

theorem line_eq (hz : ∀ o, |(θ₀ o).im| ≤ 1) (C : Point N → Option Letter) (ψ z : ℂ) :
    P.line hN θ₀ C ψ z = P.curve hN θ₀ C ψ z * P.commonPhase hN θ₀ := by
  rw [curve,Scene.ratio,P.ref_symbol,commonPhase,div_mul_div_comm,mul_assoc,
    mul_comm (P.basisValue hN θ₀),← mul_assoc,mul_div_mul_right _ _ (q.basic hN hz)]
  rfl

end Settings

end Tide

end Atlas

end Exciton
