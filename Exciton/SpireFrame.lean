module

public import Exciton.SpireMass
public import Exciton.HelixAction
public import Exciton.CircleMass

/-! Smooth positive profiles at each difference angle of the two layers. -/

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

namespace Settings
variable {P : Tide h hu hw N} (q : P.Settings K ε η γ)
include q
include hN


theorem profile_real (t : Point N → ℝ) (hp : phaseRoom ψ) :
    Shape (P.line hN (realLift t) (noneAt N) ψ) (Fintype.card (Point N)) γ P.W := by
  have hh : ∀ i, |(realLift t i).im| ≤ 1 := by simp [realLift]
  have ha := q.line_band hN hh hp
  have hb := q.line_away hN hh none_clear hp
  rw [P.none_line] at ha hb ⊢
  exact profile_shape h hu hw P.ρ (fun _ => rfl) hp.1 (q.positive hN hh).ne'
    q.span q.pos q.upper ha hb

theorem profile_pos (t : Point N → ℝ) (hp : phaseRoom ψ) :
    0 < P.line hN (realLift t) (noneAt N) ψ 0 := by
  have hh := profile_active h hu hw P.ρ (β:=P.β) (τ₀:=P.v) (κ:=P.κ₀)
    (m₀:=P.m) (c:=P.a*P.F) (P.radius hN) (γ:=γ) (W:=P.W)
      (fun θ ht ψ' he => by
        rw [← P.none_line]
        exact q.line_band hN (by simp [ht]) he)
  rw [P.none_line,profile,zero_div,add_zero]
  exact div_pos (real_positive h hu hw P.ρ hh (fun _ => rfl) hp)
    (q.positive hN (by simp [realLift]))

theorem height_eq (t : Point N → ℝ) (ψ z : ℂ) :
    height (P.line hN (realLift t) (noneAt N) ψ) z = P.reduced hN (noneAt N) ψ z t := by
  have hh : ∀ i, |(realLift t i).im| ≤ 1 := by simp [realLift]
  rw [Glide.height,q.line_eq hN hh,norm_mul,q.unit hN hh,mul_one]
  rfl

theorem branch_bound (hp : phaseRoom ψ) (t u : Point N → ℝ) :
    let H := fun w => (q.profile_real hN w hp).bottom
    |H (t+u)+H (t-u)-2*H t| ≤ 111411200*γ*dirichlet u := by
  have hi : 0 ≤ dirichlet u := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hγ := q.pos
  refine (saddle_bend (fun w => q.profile_real hN w hp)
    (show 0 ≤ 6553600*γ*dirichlet u by positivity) ?_ t).trans_eq (by ring)
  intro z hz w
  simp only [q.height_eq hN]
  exact q.dirichlet_bound hN none_clear hp hz w u

end Settings
end Tide

end Atlas

end Exciton
