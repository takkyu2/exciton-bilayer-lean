module

public import Exciton.ReadArc

/-! Quantitative passage from the absolute clock defect to a relative error per tree on the central arc. -/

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

structure Tight (s : ℕ) (a C ε η : ℝ) : Prop where
  err : 0 ≤ ε
  safe : 0 < arcFloor C ε
  scale : 0 ≤ η
  tiny : η*(2:ℝ)^6 ≤ 1/4
  fits : 6144 * delayConstant ε * Real.exp (4 * volumeFee (1024*a/s)) ≤ η * arcFloor C ε / 3

omit [NeZero s] [NeZero r] [∀ (i : Axis d), NeZero (N i)] in
theorem penalty_nn (he : 0 ≤ ε) (o : Point N) : 0 ≤ penalty D B ε o := by
  unfold penalty delayConstant
  positivity

omit [∀ (i : Axis d), NeZero (N i)] in
theorem active_lead (ha : 0 < a)
    (hc : Period (spineLaw hu hw d s r a) (bankLaw d s r a) (a*F) C₁ ε)
    (ht : withinArc d s r a F C₁ t₁) (hp : 0 < arcFloor C₁ ε)
    (hz : ∀ o, |(θ (spineId s r o)).im| ≤ 1) (hB : clear B)
    (v : ℝ) (o : Point N) :
    lead (drivenHeat h hu hw a F) κ B t₁ θ v o ≠ 0 := by
  have hh := lead_floor h hu hw κ B θ ha hc ht hp hz hB v o
  exact norm_pos_iff.mp ((div_pos (mul_pos (norm_pos_iff.mpr
    (spine_data h hu hw ha F o).active) hp) (by norm_num)).trans_le hh)

omit [∀ (i : Axis d), NeZero (N i)] in
theorem small_ratio (ha : 0 < a)
    (hc : Period (spineLaw hu hw d s r a) (bankLaw d s r a) (a*F) C₁ ε)
    (ht : withinArc d s r a F C₁ t₁) (hp : Tight s a C₁ ε η)
    (hz : ∀ o, |(θ (spineId s r o)).im| ≤ 1) (hB : clear B)
    (v : ℝ) (o : Point N) :
    penalty (drivenHeat h hu hw a F) B ε o * Real.exp (4*volumeFee (1024*a/s)) ≤
      η * ‖lead (drivenHeat h hu hw a F) κ B t₁ θ v o‖ := by
  have he := hp.err
  have hx : (6144:ℝ) ^ effort (B o) ≤ 6144 := by
    cases B o <;> norm_num [effort]
  have hy := mul_le_mul_of_nonneg_left
    (((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hx (show 0 ≤ delayConstant ε by unfold delayConstant; positivity))
      (Real.exp_pos _).le)).trans hp.fits)
    (norm_nonneg (exp (drivenHeat h hu hw a F (spineId s r o))).trace)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (lead_floor h hu hw κ B θ ha hc ht hp.safe hz hB v o) hp.scale)
  rw [penalty]
  linarith

end Atlas

end Exciton
