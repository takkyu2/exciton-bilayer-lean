module

public import Exciton.ReadExpense

/-! After dividing by the single-cell factors on the central disk the clock sums satisfy the deletion hypotheses. -/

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
variable {ω b₀ b₁ δ y : ℝ}
variable {z : ℂ} {K : ℝ}

namespace Fine
variable {hu : 0 < U} {hw : 0 < w}
variable (hC : Fine d s r hu hw a F K ε η)
include hC

omit [∀ (i : Axis d), NeZero (N i)] in
theorem ideal_ne (z : ℂ) (hθ : ∀ o, |(θ (spineId s r o)).im| ≤ 1)
    (hB : clear B) (o : Point N) : idealAt h hu hw B θ a F z o ≠ 0 :=
  mul_ne_zero (norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/3).trans_le
    (hop_floor B (hθ o) _ _ hB o))) (base_ne h hu hw hC.base.time F z o)

theorem tree_lower (hz : ‖z‖ ≤ 2) : 1/16 ≤ ‖treeOnly hu hw d s r a F z‖ :=
  hC.base.region.tree hC.arc hz

omit [∀ (i : Axis d), NeZero (N i)] in
theorem prior_ne (hz : ‖z‖ ≤ 2) (hθ : ∀ o, |(θ (spineId s r o)).im| ≤ 1)
    (hB : clear B) (o : Point N) : prior h hu hw B θ a F z o ≠ 0 := by
  rw [hC.prior_eq h B θ z o]
  exact mul_ne_zero (hC.ideal_ne h B θ z hθ hB o)
    (norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/16).trans_le (hC.tree_lower hz)))

omit [∀ (i : Axis d), NeZero (N i)] in
theorem due_small (hz : ‖z‖ ≤ 2) (hθ : ∀ o, |(θ (spineId s r o)).im| ≤ 1)
    (hB : clear B) (o : Point N) :
    due h hu hw B a F ε z o ≤ η*‖prior h hu hw B θ a F z o‖ := by
  refine (hC.per_cell h B θ ((Complex.abs_re_le_norm z).trans hz) hθ hB o).trans ?_
  rw [hC.prior_eq h B θ z o,norm_mul]
  have hh := hC.base.error.scale
  linarith [mul_le_mul_of_nonneg_left (hC.tree_lower hz)
    (show 0 ≤ η*‖idealAt h hu hw B θ a F z o‖ by positivity)]

include hN in
theorem local_bound (hz : ‖z‖ ≤ 2) (hθ : ∀ o, |(θ (spineId s r o)).im| ≤ 1)
    (hB : clear B) (hl : Whole l₀) :
    ∀ᶠ n in atTop, Knots.Local adjacent
      (activeSet h hu hw ρ B (readTime d s r a F z) θ l₀ a F n) 6 η := by
  filter_upwards [hC.all_costs h hN ρ B θ l₀ z hl hθ] with n hn
  apply scale_local (hC.prior_ne h B θ hz hθ hB) (hC.due_small h B θ hz hθ hB)
    (hC.positive_due h B z) hn _ _ adjacent_card hC.base.error.scale hC.base.error.tiny
  · exact empty_weight ..
  exact fun hd hs => blemish_independent h hu hw hN ρ _ _ _ _ _ _ _ _ n hd (clear_ears hd hs n)

end Fine

end Atlas

end Exciton
