module

public import Exciton.UmberSource

/-! At zero twist the blank profile is even, and conjugation reverses each inserted mark. -/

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

theorem zero_energy (hr : P.ρ = 0) (t : Point N → ℝ) :
    P.energy (-t) = P.energy t := by
  have he (x y : ℝ) : Real.cos (-x - -y) = Real.cos (x-y) := by
    rw [show -x - -y = -(x-y) by ring,Real.cos_neg]
  simp only [energy,spinCost,hr,Pi.zero_apply,mul_zero,sub_zero,Pi.neg_apply,he]

theorem radius_even (hr : P.ρ = 0) (t : Point N → ℝ) :
    P.radius hN (realLift (-t)) = P.radius hN (realLift t) := by
  rw [radius,radius,P.scale_mass hN,P.scale_mass hN,P.zero_energy hr]

theorem symbol_bar (t : Point N → ℝ) (C : Point N → Option Letter) :
    conj (P.symbol (realLift t) C) = P.symbol (realLift (-t)) C := by
  rw [symbol,symbol,labelValue,labelValue,map_prod]
  refine prod_congr rfl fun o _ => ?_
  cases C o <;> simp [nameOf,markValue,copyAngle,realLift,Coupled.phase_bar]

theorem line_bar (hr : P.ρ = 0) (t : Point N → ℝ) (C : Point N → Option Letter)
    (hp : phaseRoom ψ) (z : ℂ) :
    conj (P.line hN (realLift t) C ψ z) = P.line hN (realLift (-t)) C ψ (conj z) := by
  have he : -P.ρ = P.ρ := by rw [hr,neg_zero]
  rw [line,line,profile,profile,map_div₀,reverse_source h hu hw P.ρ _ _ _ _ _ _ _ hp.1,he,
    map_mul,P.symbol_bar,P.radius_even hN hr,map_add,map_div₀,Complex.conj_ofReal,Complex.conj_ofReal]
  simp only [radius,Complex.conj_ofReal]

theorem line_even (hr : P.ρ = 0) (t : Point N → ℝ) (hp : phaseRoom ψ) :
    P.line hN (realLift (-t)) (noneAt N) ψ = P.line hN (realLift t) (noneAt N) ψ := by
  funext z
  have he := (P.line_bar hN hr t (noneAt N) hp (conj z)).symm.trans
    (P.profile_reflect hN t hp (conj z))
  rwa [starRingEnd_self_apply] at he

end Tide

end Atlas

end Exciton
