module

public import Exciton.CircleFace

/-! The change of the real cosine energy has precisely the opposite sign to the exponential increment. -/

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

open Reservoir
variable {ω b₀ b₁ δ₀ y K ε η γ v : ℝ}

open Defect
variable {L m₀ : ℕ} {θ₀ : Point N → ℂ}

variable {m : ℕ} {ξ χ : Point N → ℝ}

def realLift (ξ : Point N → ℝ) (o : Point N) : ℂ := ξ o

theorem plain_cost (a κ : ℝ) (ξ : Point N → ℝ) :
    spinCost (side s r) (faceTotal h hu hw a κ) ρ ξ =
      ∑ o, ∑ q : Reach d, strengthAt h hu hw a κ q *
        (1 - Real.cos (ξ o - ξ (Torus.tip (o,q.val.1)) - 2*(side s r q.val.1 * ρ q.val.1))) :=
  sum_congr rfl fun o _ => merge_faces h hu hw a κ
    (fun i => 1 - Real.cos (ξ o - ξ (Torus.tip (o,i)) - 2*(side s r i * ρ i)))

theorem cost_change (a κ t : ℝ) (ξ χ : Point N → ℝ) :
    landscape h hu hw ρ κ (Tide.copyAngle s r (realLift χ)) a t -
    landscape h hu hw ρ κ (Tide.copyAngle s r (realLift ξ)) a t =
    ((spinCost (side s r) (faceTotal h hu hw a κ) ρ ξ -
      spinCost (side s r) (faceTotal h hu hw a κ) ρ χ : ℝ) : ℂ) := by
  rw [plain_cost,plain_cost,landscape,landscape,← sum_sub_distrib,← sum_sub_distrib,
    Complex.ofReal_sum]
  refine sum_congr rfl fun o _ => ?_
  rw [← sum_sub_distrib,← sum_sub_distrib,Complex.ofReal_sum]
  refine sum_congr rfl fun q _ => ?_
  simp only [cosineTerm,Tide.copyAngle,registerHome,realLift,Complex.ofReal_sub,
    Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_cos,Complex.ofReal_one,
    Complex.ofReal_ofNat,mul_neg,← sub_eq_add_neg]
  ring

omit [∀ i, NeZero (N i)] in
theorem grid_lift (u : Point N → Fin L) :
    realLift (gridAngle L u) = mesh L ∘ u := by
  funext o
  simp [gridAngle,mesh,realLift]

end Atlas

end Exciton
