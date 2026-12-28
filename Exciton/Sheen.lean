module

public import Exciton.PearlMix
public import Exciton.LocatorLine
public import Exciton.NacreCompare

/-! Removing the auxiliary phase from the charge-arc ratios at complex angles. -/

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

open Knots
variable {i : Point N} {k₀ : ℕ}

variable {j : Point N} {x y x' y' : ℂ}

variable {b₁ b₂ b₃ : Bool}

variable {t₀ : Point N → ℝ}


def gaugeArc (θ : Point N → ℂ) (ψ : ℂ) (C : Point N → Option Letter) :=
  Glide.arc (P.curve hN θ C ψ) (Real.pi*P.W) 0

def imprint (θ : Point N → ℂ) (ψ : ℂ) (C : Point N → Option Letter) :=
  P.gaugeArc hN θ ψ C / P.gaugeArc hN θ ψ (noneAt N)

theorem rotated_smooth (θ φ : Point N → ℂ) (C : Point N → Option Letter) (ψ : ℂ) :
    Differentiable ℂ (P.rotated hN θ φ C ψ) := by
  unfold rotated profile
  simp only [read_tag,tagged_eq]
  exact (tag_diff _ _ _ _ _).div_const _

theorem imprint_turn (θ : Point N → ℂ) (a : ℂ) (ψ : ℂ) (hc : clear C) :
    P.imprint hN (fun o => θ o + a) ψ C = P.imprint hN θ ψ C := by
  have he (A : Point N → Option Letter) (ha : clear A) :
      P.curve hN (fun o => θ o+a) A ψ = P.curve hN θ A ψ :=
    funext (P.curve_turn hN θ a ha ψ)
  rw [imprint,gaugeArc,gaugeArc,he _ hc,he _ none_clear]
  rfl

theorem imprint_repeat (ht : parallel θ φ) (C : Point N → Option Letter) (ψ : ℂ) :
    P.imprint hN θ ψ C = P.imprint hN φ ψ C := by
  have he (A : Point N → Option Letter) : P.curve hN θ A ψ = P.curve hN φ A ψ :=
    funext (P.curve_repeat hN ht A ψ)
  rw [imprint,gaugeArc,gaugeArc,he,he]
  rfl

namespace Settings
variable {P : Tide h hu hw N} (q : P.Settings K ε η γ)
include q
include hN


theorem rotated_arc (ht : coverBand θ) (φ : Point N → ℂ)
    (C : Point N → Option Letter) (ψ : ℂ) :
    Glide.arc (P.rotated hN θ φ C ψ) (Real.pi*P.W) 0 =
      P.commonPhase hN θ * P.gaugeArc hN φ ψ C := by
  rw [gaugeArc,← arc_scale]
  exact congrArg (fun f => Glide.arc f (Real.pi*P.W) 0)
    (funext fun z => (q.rotated_eq hN ht φ C ψ z).trans (mul_comm ..))

theorem imprint_eq (t : Point N → ℝ) (ψ : ℂ) (C : Point N → Option Letter) :
    P.imprint hN (realLift t) ψ C = P.indicated hN t ψ C := by
  have ht : coverBand (realLift t) := by simp [coverBand,realLift]
  have ha (A : Point N → Option Letter) :
      P.sectorArc hN t ψ A = P.commonPhase hN (realLift t)*P.gaugeArc hN (realLift t) ψ A := by
    rw [sectorArc,gaugeArc,← arc_scale]
    exact congrArg (fun f => Glide.arc f (Real.pi*P.W) 0)
      (funext fun z => (q.line_eq hN ht A ψ z).trans (mul_comm ..))
  have hu := norm_ne_zero_iff.mp (ne_of_eq_of_ne (q.unit hN ht) one_ne_zero)
  rw [indicated,ha,ha,mul_div_mul_left _ _ hu,imprint]

end Settings
end Tide

end Atlas

end Exciton
