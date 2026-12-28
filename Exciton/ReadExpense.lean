module

public import Exciton.ReadChargeCost
public import Exciton.CensusTotal

/-! Uniform absolute estimates retain the unnormalized tree transform even at its zeros. -/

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

def idealAt (a F : ℝ) (z : ℂ) (o : Point N) :=
  nameOf (tiltIndex hu hw d s r a F) ((motif d).transverse s r hw hu a F)
    (θ (spineId s r o)) (B o) * baseAmp h hu hw a F z o

def prior (a F : ℝ) (z : ℂ) :=
  lead (drivenHeat h hu hw a F) ((motif d).transverse s r hw hu a F) B
    (readTime d s r a F z) θ (tiltIndex hu hw d s r a F)

def due (a F ε : ℝ) (z : ℂ) (o : Point N) :=
  penalty (drivenHeat h hu hw a F) B ε o *
    ‖numberTag loadAt (readTime d s r a F z) (spineId s r o)‖ *
    Real.exp (4*volumeFee (1024*a/s))

def excess (a F : ℝ) (z : ℂ) (n : ℕ) :=
  blemish h hu hw ρ (drivenHeat h hu hw a F) ((motif d).transverse s r hw hu a F)
    B (readTime d s r a F z) θ l₀ a (tiltIndex hu hw d s r a F) n

namespace Fine
variable {hu : 0 < U} {hw : 0 < w}
variable (hC : Fine d s r hu hw a F K ε η)
include hC

omit [∀ (i : Axis d), NeZero (N i)] in
theorem prior_eq (z : ℂ) (o : Point N) :
    prior h hu hw B θ a F z o = idealAt h hu hw B θ a F z o * treeOnly hu hw d s r a F z := by
  rw [prior,lead,idealAt,tree_equal h hu hw hC.base.time,mul_assoc]

omit [∀ (i : Axis d), NeZero (N i)] in
theorem positive_due (z : ℂ) (o : Point N) : 0 ≤ due h hu hw B a F ε z o :=
  mul_nonneg (mul_nonneg (penalty_nn _ B hC.base.error.err o) (norm_nonneg _)) (Real.exp_pos _).le

omit [∀ (i : Axis d), NeZero (N i)] in
theorem cost_bound (hx : |z.re| ≤ 2) (o : Point N) :
    due h hu hw B a F ε z o ≤ ‖baseAmp h hu hw a F z o‖ * expense s a K ε := by
  have he := hC.base.error.err
  have hh : (6144:ℝ)^effort (B o) ≤ 6144 := by cases B o <;> norm_num [effort]
  have hh' := mul_le_mul_of_nonneg_right hh
    (show 0 ≤ delayConstant ε by unfold delayConstant; positivity)
  have hd := mul_le_mul (hC.bare_loss h hx o) hh'
    (by unfold delayConstant; positivity) (by positivity)
  have ht := mul_le_mul_of_nonneg_right hd (Real.exp_pos (4 * volumeFee (1024*a/s))).le
  unfold due Atlas.penalty expense
  linarith

omit [∀ (i : Axis d), NeZero (N i)] in
theorem per_cell (hx : |z.re| ≤ 2) (hz : ∀ o, |(θ (spineId s r o)).im| ≤ 1) (hB : clear B) (o : Point N) :
    due h hu hw B a F ε z o ≤ ‖idealAt h hu hw B θ a F z o‖ * (η/16) := by
  refine (hC.cost_bound h B hx o).trans ?_
  rw [idealAt,norm_mul]
  have ht := hC.base.error.scale
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hop_floor B (hz o) _ _ hB o) (norm_nonneg _)) (by positivity))
  linarith [mul_le_mul_of_nonneg_left hC.slip (norm_nonneg (baseAmp h hu hw a F z o))]

include hN in
theorem all_costs (z : ℂ) (hl : Whole l₀) (hz : ∀ o, |(θ (spineId s r o)).im| ≤ 1) :
    ∀ᶠ n in atTop, ∀ A, ‖excess h hu hw ρ B θ l₀ a F z n A‖ ≤
      ∏ o ∈ A, due h hu hw B a F ε z o := by
  filter_upwards [complex_clock h hu hw hN ρ B θ l₀ hC.base.time.le hC.base.field
    hC.base.error.err hC.base.rates hC.base.offset hl hz] with n hn
  exact (hn (readTime d s r a F z)).2

end Fine

end Atlas

end Exciton
