module

public import Exciton.BraceUniform
public import Exciton.ArcProjection
public import Exciton.ReadNumber

/-! Fixed physical data shared by all insertion, angular and contour variables. -/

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

structure Tide (N : Axis d → ℕ) [∀ i, NeZero (N i)] where
  ρ : Axis d → ℝ
  δ : BayPair h hu hw N → ℝ
  β : ℝ
  v : ℝ
  a : ℝ
  F : ℝ
  m : ℕ

namespace Tide
open Glide Reservoir
variable {h : Wide s r} {hu : 0 < U} {hw : 0 < w}
variable (P : Tide h hu hw N)
variable {K ε η γ : ℝ} {θ₀ : Point N → ℂ} {ψ z₀ : ℂ}

def κ₀ := (motif d).transverse s r hw hu P.a P.F
def W := spanR d s r P.a P.F

def copyAngle (s r : ℕ) (θ : Point N → ℂ) (j : BlockId s r N) := θ (registerHome j)

def atPoint (θ : Point N → ℂ) (C : Point N → Option Letter) (ψ z : ℂ) : Scene h hu hw N :=
  ⟨P.ρ,P.δ,P.β,P.v,P.a,P.F,z,ψ,copyAngle s r θ,C,univ.toList⟩

def basisValue (hN : ∀ i, 3 ≤ N i) (θ : Point N → ℂ) :=
  (P.atPoint θ (noneAt N) 0 0).reference hN P.m

def radius (hN : ∀ i, 3 ≤ N i) (θ : Point N → ℂ) : ℂ := ‖P.basisValue hN θ‖

def symbol (θ : Point N → ℂ) (C : Point N → Option Letter) :=
  labelValue hu hw C (copyAngle s r θ) P.a P.F

def curve (hN : ∀ i, 3 ≤ N i) (θ : Point N → ℂ) (C : Point N → Option Letter) (ψ z : ℂ) :=
  (P.atPoint θ C ψ z).ratio hN P.m

def sample (θ : Point N → ℂ) (C : Point N → Option Letter) :=
  microSector h hu hw P.ρ P.β P.v P.κ₀ P.m θ C

structure Settings (K ε η γ : ℝ) : Prop where
  signs : SignsAt h hu hw N P.δ
  time : P.β*P.v^2 = P.a*U
  fine : Fine d s r hu hw P.a P.F K ε η
  small : 6*ε + 1152*η ≤ γ
  pos : 0 < γ
  upper : γ ≤ 1/1000000
  chosen : ∃ a₀ a₁ T u y : ℝ, Scene.Works h hu hw d a₀ a₁ T η u ∧
    P.a ∈ Set.Icc a₀ a₁ ∧ P.F ∈ Set.Icc 0 T ∧ |P.v| ≤ u ∧
    centeredFor hu hw d s r P.a P.F y ∧ 0 ≤ y ∧ y ≤ 1 ∧
    (P.m:ℝ) = (1+y)*Fintype.card (Sites s r N)/2

theorem ref_symbol (hN : ∀ i, 3 ≤ N i) (θ : Point N → ℂ)
    (C : Point N → Option Letter) (ψ z : ℂ) :
    (P.atPoint θ C ψ z).reference hN P.m = P.symbol θ C * P.basisValue hN θ := by
  simp only [Scene.reference,basisValue,atPoint,normalizer,symbol,labelValue]
  have he (o : Point N) : nameOf (tiltIndex hu hw d s r P.a P.F) P.κ₀
      (copyAngle s r θ (spineId s r o)) (noneAt N o) = 1 := rfl
  simp only [κ₀] at he
  simp only [he,prod_const_one]
  ring

end Tide

end Atlas

end Exciton
