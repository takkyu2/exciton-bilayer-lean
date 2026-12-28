module

public import Exciton.HelixWalk

/-! The directed torus energy, with exactly one positive edge per base and axis. -/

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

def dirichlet (u : Point N → ℝ) := ∑ i, ∑ a, (u i-u (Torus.tip (i,a)))^2

theorem charges_image {X Y : Type} [DecidableEq Y] (f : X → Y) (g : Y → ℝ)
    (hg : ∀ y, 0 ≤ g y) (S : Finset X) : ∑ y ∈ S.image f, g y ≤ ∑ i ∈ S, g (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [image_insert,sum_insert hi]
    by_cases he : f i ∈ S.image f
    · rw [insert_eq_of_mem he]
      exact ih.trans (le_add_of_nonneg_left (hg _))
    rw [sum_insert he]
    exact add_le_add le_rfl ih

omit [∀ i, NeZero (N i)] in
theorem across (u : Point N → ℝ) (i : Point N) :
    ∑ z ∈ adjacent i, (u i-u z)^2 ≤
      (∑ a, (u i-u (Torus.tip (i,a)))^2) + ∑ a, (u i-u (i-Torus.unit N a))^2 := by
  let g (z : Point N) := (u i-u z)^2
  have hg (z) : 0 ≤ g z := sq_nonneg _
  refine le_trans ?_ (add_le_add (charges_image (fun a => Torus.tip (i,a)) g hg univ)
    (charges_image (fun a => i-Torus.unit N a) g hg univ))
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => hg _)

theorem neighbor_energy (u : Point N → ℝ) :
    ∑ i, ∑ z ∈ adjacent i, (u i-u z)^2 ≤ 2*dirichlet u := by
  refine (sum_le_sum (s:=univ) fun i _ => across u i).trans_eq ?_
  rw [sum_add_distrib,two_mul,dirichlet]
  refine congrArg (_ + ·) ?_
  rw [sum_comm,sum_comm (f:=fun i a => (u i-u (Torus.tip (i,a)))^2)]
  refine sum_congr rfl fun a _ => ?_
  refine Eq.trans ?_ ((Equiv.subRight (Torus.unit N a)).sum_comp
    (fun i => (u i-u (Torus.tip (i,a)))^2))
  exact sum_congr rfl fun i _ => by simp [Torus.tip,sub_sq_comm]

theorem tail_gradient (u : Point N → ℝ) :
    ∑ i, tailEnergy u i ≤ 80*dirichlet u :=
  (tail_cost u).trans ((mul_le_mul_of_nonneg_left (neighbor_energy u)
    (by norm_num : (0:ℝ) ≤ 40)).trans_eq (by ring))

end Tide

end Atlas

end Exciton
