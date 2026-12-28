module

public import Exciton.HelixTrace
public import Exciton.HelixStrain
public import Exciton.HelixEnergy

/-! Uniform control of the angle correction in nearest-neighbor energy. -/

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

theorem rigid (hc : clear C) (ψ z : ℂ) : Rigid (P.reduced hN C ψ z) := by
  intro t a
  simp only [reduced,action,Pi.add_apply,Complex.ofReal_add,P.curve_turn hN _ _ hc]

theorem strain_gradient (hg : 0 ≤ γ) (u : Point N → ℝ) :
    ∑ i, ∑ j, interaction γ i j * (u i-u j)^2 ≤ 6553600*γ*dirichlet u := by
  have ht (i j : Point N) : interaction γ i j ≤ 81920*γ*damp i j :=
    (le_mul_of_one_le_left (interaction_nn hg i j)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=distance i j))).trans
        (reach_bound hg (distance i j))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (tail_gradient u)
    (show 0 ≤ 81920*γ by positivity)).trans_eq (by ring))
  simp only [tailEnergy,mul_sum,← mul_assoc]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (ht i j) (sq_nonneg _)

namespace Settings
variable {P : Tide h hu hw N} (q : P.Settings K ε η γ)
include q
include hN


theorem dirichlet_bound (hc : clear C) (hp : phaseRoom ψ) (hz : ‖z₀‖ ≤ 2)
    (t u : Point N → ℝ) :
    let F := P.reduced hN C ψ z₀
    |F (t+u)+F (t-u)-2*F t| ≤ 6553600*γ*dirichlet u :=
  ((q.flat hN hc hp hz).strain_sq (P.rigid hN hc ψ z₀)
    (interaction_nn q.pos.le) (interaction_symm γ) t u).trans (strain_gradient q.pos.le u)

end Settings
end Tide

end Atlas

end Exciton
