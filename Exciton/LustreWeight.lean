module

public import Exciton.LustreSpec
public import Exciton.SheenPair
public import Exciton.SpireMix

/-! An exact positive branch weight is the modulus of its gauge-free arc. -/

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


variable {tol : ℝ}

def intensity (ψ : ℂ) (t : Point N → ℝ) := (P.sectorArc hN t ψ (noneAt N)).re

namespace Settings
variable {P : Tide h hu hw N} (q : P.Settings K ε η γ)
include q
include hN

variable (hp : phaseRoom ψ) (hs : 128*(1+Real.pi*P.W) ≤ γ*Fintype.card (Point N))
include hp hs

theorem intensity_eq (t : Point N → ℝ) :
    (P.intensity hN ψ t : ℂ) = P.sectorArc hN t ψ (noneAt N) :=
  Complex.ext rfl (Complex.pos_iff.mp (q.arc_weight hN hp t hs)).2

theorem intensity_pos (t : Point N → ℝ) : 0 < P.intensity hN ψ t :=
  (Complex.pos_iff.mp (q.arc_weight hN hp t hs)).1

theorem intensity_norm (t : Point N → ℝ) :
    P.intensity hN ψ t = ‖P.gaugeArc hN (realLift t) ψ (noneAt N)‖ := by
  have ht : coverBand (realLift t) := by simp [coverBand,realLift]
  have he : P.sectorArc hN t ψ (noneAt N) =
      P.commonPhase hN (realLift t)*P.gaugeArc hN (realLift t) ψ (noneAt N) := by
    rw [sectorArc,gaugeArc,← arc_scale]
    exact congrArg (fun f => Glide.arc f (Real.pi*P.W) 0)
      (funext fun z => (q.line_eq hN ht (noneAt N) ψ z).trans (mul_comm ..))
  rw [← q.intensity_eq hN hp hs] at he
  have hr := congrArg norm he
  rw [Complex.norm_real,Real.norm_of_nonneg (q.intensity_pos hN hp hs t).le,norm_mul,
    q.unit hN ht,one_mul] at hr
  exact hr

theorem intensity_turn (t : Point N → ℝ) (u : ℝ) :
    P.intensity hN ψ (fun o => t o+u) = P.intensity hN ψ t := by
  rw [q.intensity_norm hN hp hs,q.intensity_norm hN hp hs,gaugeArc,gaugeArc,
    show realLift (fun o => t o + u) = fun o => realLift t o + u from
      funext fun _ => Complex.ofReal_add ..,funext (P.curve_turn hN (realLift t) u none_clear ψ)]

theorem intensity_periodic (t : Point N → ℝ) (j : Point N) :
    P.intensity hN ψ (t+Pi.single j (2*Real.pi)) = P.intensity hN ψ t := by
  have he : parallel (realLift (t+Pi.single j (2*Real.pi))) (realLift t) := by
    intro o
    by_cases ho : o = j
    · right; simp [ho,realLift]
    left; simp [realLift,ho]
  rw [q.intensity_norm hN hp hs,q.intensity_norm hN hp hs,gaugeArc,gaugeArc,
    funext (P.curve_repeat hN he (noneAt N) ψ)]

end Settings
end Tide

end Atlas

end Exciton
