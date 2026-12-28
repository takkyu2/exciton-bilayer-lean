module

public import Exciton.EchoMetric
public import Exciton.EchoMixed

/-! A volume-independent exponential row sum for the mixed differences. -/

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

def interaction (γ : ℝ) (i j : Point N) := 8*reachCost γ (distance i j)

omit [∀ i, NeZero (N i)] in
theorem interaction_nn (hg : 0 ≤ γ) (i j : Point N) : 0 ≤ interaction γ i j := by
  unfold interaction reachCost fade
  positivity

theorem interaction_symm (γ : ℝ) (i j : Point N) :
    interaction γ i j = interaction γ j i := by rw [interaction,distance_rev,interaction]

theorem reach_bound (hg : 0 ≤ γ) (l : ℕ) :
    2^l * (8*reachCost γ l) ≤ 81920 * γ * (1/8)^l := by
  have he : (1/16:ℝ)^(l-2) ≤ 256*(1/16:ℝ)^l := by
    have hh := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num)
      (by omega : l ≤ l-2+2)
    rw [pow_add] at hh
    linarith
  rw [show (1/8:ℝ)^l = 2^l * (1/16:ℝ)^l by rw [← mul_pow]; norm_num,reachCost,fade]
  linarith [mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ (2:ℝ)^l*γ)]

theorem interaction_sum (hg : 0 ≤ γ) (i : Point N) :
    ∑ j, 2^distance i j * interaction γ i j ≤ 327680 * γ := by
  refine (sum_le_sum (s:=univ) fun j _ => reach_bound hg (distance i j)).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (damp_sum i)
    (by positivity : 0 ≤ 81920*γ)).trans_eq (by ring)

end Tide

end Atlas

end Exciton
