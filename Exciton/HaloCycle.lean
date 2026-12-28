module

public import Exciton.HelixAction
public import Exciton.CircleCost

/-! One full period in any chosen set of cells in the microscopic reading. -/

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

def parallel (θ φ : Point N → ℂ) :=
  ∀ i, θ i = φ i ∨ θ i = φ i + 2*Real.pi

theorem phase_repeat {t v : ℂ} (ht : t = v ∨ t = v + 2*Real.pi) (m : ℤ) :
    Coupled.phase t m = Coupled.phase v m := by
  rcases ht with rfl|rfl
  · rfl
  have he : Coupled.phase (2*Real.pi) m = 1 := by
    rw [Coupled.phase,mul_assoc,Complex.exp_int_mul_two_pi_mul_I]
  rw [Helix.pivot,he,mul_one]

theorem meter_repeat (ht : parallel θ φ) (κ : ℝ) :
    fullMeter h hu hw κ θ = fullMeter h hu hw κ φ := by
  have he (Q : Finset (Point N)) :
      (reports_lens h hu hw κ θ).collect Q = (reports_lens h hu hw κ φ).collect Q := by
    induction Q using Finset.induction_on with
    | empty => simp [Reports.collect_empty]
    | @insert o S ho ih =>
      refine ((reports_lens h hu hw κ θ).collect_insert ho).trans
        ((congrArg₂ (· * ·) ?_ ih).trans ((reports_lens h hu hw κ φ).collect_insert ho).symm)
      simp only [lenses,lens,Coupled.rotor,phase_repeat (ht o)]
  exact he univ

theorem cosine_repeat (ht : parallel θ φ) : P.cosineField θ = P.cosineField φ := by
  unfold cosineField landscape
  refine sum_congr rfl fun o _ => sum_congr rfl fun u _ => ?_
  let i := Torus.tip (o,u.val.1)
  have he (a : ℂ) :
      Complex.cos (θ o-θ i+a) = Complex.cos (φ o-φ i+a) := by
    rcases ht o with h₁|h₁ <;> rcases ht i with h₂|h₂ <;> rw [h₁,h₂]
    · rw [show φ o - (φ i + 2*Real.pi)+a = φ o - φ i + a - 2*Real.pi by ring,
        Complex.cos_sub_two_pi]
    · rw [show φ o + 2*Real.pi - φ i + a = φ o - φ i + a + 2*Real.pi by ring,
        Complex.cos_add_two_pi]
    rw [add_sub_add_right_eq_sub]
  simp only [cosineTerm,copyAngle,registerHome]
  rw [he]

theorem label_repeat (ht : parallel θ φ) (C : Point N → Option Letter) :
    P.symbol θ C = P.symbol φ C := by
  refine prod_congr rfl fun o _ => ?_
  cases hc : C o <;>
    simp only [copyAngle,registerHome,nameOf,markValue,phase_repeat (ht o)]

end Tide

end Atlas

end Exciton
