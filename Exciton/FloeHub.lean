module

public import Exciton.FloeLevel

/-! Read uniform source values from a single spatial perturbation after integrating all shifts. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}


open Glaze MeasureTheory Filter Topology Real
variable {A : ι → ℝ} {Λ D R α β γ ε : ℝ} {φ ψ f g : Wind N → ℝ}
    {p w : Wind N} {l₀ : List (Wind N)} {B : ℕ}

variable {F : List (ℕ × Packet N)} {L : List (Packet N)}
    {a : ι} {c : Row F → Point N} {e : Row F → Edges N} {J : Type} [Fintype J]

open Saddle
variable {ξ η τ : ℝ} {φ₀ : Wind N → ℝ} {Φ : ℝ → Wind N → ℝ} {C : ℝ → ℝ}

abbrev sizeR (N : ι → ℕ) [∀ i, NeZero (N i)] := (Fintype.card (Point N) : ℝ)

structure Extended (Φ : ℝ → Wind N → ℝ) (φ₀ ψ : Wind N → ℝ) (C : ℝ → ℝ) : Prop
    extends Band Φ φ₀ (sizeR N) where
  tame : Tame ψ
  bound : Rectangles ψ (1/64)
  base : ContinuousOn C room
  ceiling : ∀ x t : ℝ, x ∈ room → x+t ∈ room → x-t ∈ room →
    C (x+t) + C (x-t) - 2*C x ≤ (1/2+Saddle.slack/2)*sizeR N*t^2
  variation : ∀ x ∈ room, ∀ y ∈ room, ∀ q,
    |Φ x q - Φ y q| ≤ |C x-C y| + sizeR N * |x-y|
  rise : ∀ x ∈ room, 1/16 ≤ |x| → ∀ q, Φ x q - Φ 0 q ≤ -sizeR N/10000
  read : ∀ x ∈ room, ∀ q, cleared q → Φ x q = ψ (sourceLine N x + q) - C x

def hub (A : ι → ℝ) (Λ : ℝ) (F : List (ℕ × Packet N)) (e : Row F → Edges N)
    (Φ : ℝ → Wind N → ℝ) (x : ℝ) :=
  log (centerAt A Λ F e (shell (Φ x)) 0)

namespace Extended
variable (h : Extended Φ φ₀ ψ C)
include h

theorem translated (A : ι → ℝ) (Λ : ℝ) (e : Row F → Edges N)
    (hx : ξ ∈ room) :
    centerAt A Λ F e (shell (Φ ξ)) 0 =
      exp (C ξ + ‖sourceLine N ξ‖^2/2) * centerAt A Λ F e (shell ψ) (sourceLine N ξ) := by
  unfold centerAt central
  rw [mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_left_comm,zero_add]
  congr 1
  rw [anchored,anchored,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have hp := cleared_total A Λ e σ t
  simp only [add_assoc,shell,h.read ξ hx _ hp,norm_sourceLine_add hp,← exp_add]
  congr 1
  ring

theorem identity (d : GaussianDomain A N Λ) (e : Row F → Edges N)
    (hx : ξ ∈ room) :
    hub A Λ F e Φ ξ = C ξ + ‖sourceLine N ξ‖^2/2 +
      logCentral A Λ (shifts A Λ F e) (fees F) ψ (sourceLine N ξ) := by
  have hp : 0 < centerAt A Λ F e (shell ψ) (sourceLine N ξ) := d.central_pos h.tame _
  rw [hub,h.translated A Λ e hx,log_mul (exp_pos _).ne' hp.ne',log_exp]
  rfl

end Extended

end Exciton.Boreas.Vortex
