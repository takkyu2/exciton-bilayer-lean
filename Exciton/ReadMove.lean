module

public import Exciton.ReadStable
public import Exciton.ReadSame

/-! Changing one observed letter has a small relative cost independent of the distance to other insertions. -/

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
  {p q : Spot} {t v : ℤ} {x y : Wood d s r}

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


open Clockwork
variable {n' m' : ℕ} {l₀ : List (Event N)} {θ : BlockId s r N → ℂ}

variable (D : ∀ i : BlockId s r N, Mat (Register i)) (κ : ℝ) (B : Point N → Option Letter)
  (t₀ : ℂ) (θ : BlockId s r N → ℂ) (l₀ : List (Event N)) (S : Finset (Beats (Event N) n'))
variable {v₂ g ε : ℝ}
open Census
open Filter Topology
variable {a : ℝ}
open Knots
variable {A L : Finset (Point N)} {η : ℝ}
open Reservoir
variable {t₁ C₁ : ℝ}

variable (B' : Point N → Option Letter)

include hN in
theorem ratio_change (hC : Calibrated d s r hu hw a F C₁ ε η)
    (ht : withinArc d s r a F C₁ t₁)
    (hz : ∀ o, |(θ (spineId s r o)).im| ≤ 1) (hB : clear B) (hb : clear B')
    (i : Point N) (hs : ∀ o, o ≠ i → B o = B' o) :
    ‖ratioAt h hu hw ρ B' t₁ θ a F / ratioAt h hu hw ρ B t₁ θ a F - 1‖ ≤
      3 * (η*2^6) := by
  have hh := stability h hu hw hN ρ B θ _ hC ht hz hB (entire _)
  have hh' := stability h hu hw hN ρ B' θ _ hC ht hz hb (entire _)
  apply hh.change_one hh' i
  intro n S hi
  exact same_set h hu hw ρ B t₁ θ _ B'
    (fun o ho => hs o (by rintro rfl; exact hi ho)) a F n

include hN in
theorem angular_change (hC : Calibrated d s r hu hw a F C₁ ε η)
    (ht : withinArc d s r a F C₁ t₁)
    (hz : ∀ o, |(θ (spineId s r o)).im| ≤ 1) (hB : clear B) (hb : clear B')
    (i : Point N) (hs : ∀ o, o ≠ i → B o = B' o) :
    ‖angular h hu hw ρ B' t₁ θ a F / angular h hu hw ρ B t₁ θ a F /
      (labelValue hu hw B' θ a F / labelValue hu hw B θ a F) - 1‖ ≤ 3 * (η*2^6) := by
  have hh := ratio_change h hu hw hN ρ B θ B' hC ht hz hB hb i hs
  have hi : idealValue h hu hw ρ θ a F ≠ 0 := Complex.exp_ne_zero _
  have h₀ := label_ne hu hw B θ hz hB a F
  have h₁ := label_ne hu hw B' θ hz hb a F
  have h₂ := cut_live h hu hw hC.time hC.region ht hC.error.safe N
  rw [angular_eq h hu hw ρ B' θ hC ht hz hb,angular_eq h hu hw ρ B θ hC ht hz hB,standard,standard,
    mul_div_mul_comm,mul_div_mul_left _ _ hi,mul_div_mul_right _ _ h₂,
    mul_div_cancel_left₀ _ (div_ne_zero h₁ h₀)]
  exact hh

end Atlas

end Exciton
