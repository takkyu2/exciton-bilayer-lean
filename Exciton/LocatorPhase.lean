module

public import Exciton.TideProject
public import Exciton.LocatorArc

/-! Remove the explicit cosine increment before comparing two canonical readings. -/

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
variable {d : Bool} {s r : ℕ} [NeZero s] [NeZero r] {i j : ℕ} {b : Bool}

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

variable {φ : Point N → ℂ}

def cosineField (θ : Point N → ℂ) :=
  landscape h hu hw P.ρ P.κ₀ (copyAngle s r θ) P.a (tiltIndex hu hw d s r P.a P.F)

def adjustment (θ φ : Point N → ℂ) (C : Point N → Option Letter) :=
  P.symbol φ C * Complex.exp (P.cosineField φ - P.cosineField θ)

theorem ref_turn (hN : ∀ i, 3 ≤ N i) (θ φ : Point N → ℂ)
    (C : Point N → Option Letter) (ψ z : ℂ) :
    (P.atPoint φ C ψ z).reference hN P.m =
      P.adjustment θ φ C * P.basisValue hN θ := by
  rw [P.ref_symbol,adjustment,Complex.exp_sub,mul_assoc]
  refine congrArg (_ * ·) ?_
  simp only [basisValue,Scene.reference,atPoint,normalizer,none_label,idealValue,cosineField,κ₀]
  field_simp

def rotated (hN : ∀ i, 3 ≤ N i) (θ φ : Point N → ℂ) (C : Point N → Option Letter) (ψ : ℂ) :=
  profile h hu hw P.ρ P.β P.v P.κ₀ P.m φ C P.W (P.a*P.F)
    (P.adjustment θ φ C * P.radius hN θ) ψ

namespace Settings
variable {P : Tide h hu hw N} (q : P.Settings K ε η γ)
include q
include hN

theorem rotated_eq (hz : ∀ o, |(θ₀ o).im| ≤ 1) (φ : Point N → ℂ)
    (C : Point N → Option Letter) (ψ z : ℂ) :
    P.rotated hN θ₀ φ C ψ z = P.curve hN φ C ψ z * P.commonPhase hN θ₀ := by
  rw [curve,Scene.ratio,P.ref_turn hN θ₀,commonPhase,div_mul_div_comm,mul_assoc,
    mul_comm (P.basisValue hN θ₀),← mul_assoc,mul_div_mul_right _ _ (q.basic hN hz)]
  rfl

end Settings

end Tide

end Atlas

end Exciton
