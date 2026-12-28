module

public import Exciton.Stiffness

/-! Finite angular ensembles. The twist variable is a phase per microscopic lattice step. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
variable {K ρ : ι → ℝ} {ε : ℝ} {L : ℕ} {W : (Point N → ℝ) → ℝ}

def gridAngle (L : ℕ) (f : Point N → Fin L) (o : Point N) : ℝ :=
  (f o).val * (2 * Real.pi / L)

def spinCost (P : ι → ℕ) (K ρ : ι → ℝ) (θ : Point N → ℝ) : ℝ :=
  ∑ o, ∑ i, K i * (1 - Real.cos (θ o - θ (tip (o,i)) - 2*(P i * ρ i)))

def angularMean (L : ℕ) (W : (Point N → ℝ) → ℝ) (b : (Point N → ℝ) → ℝ) :=
  (∑ f, W (gridAngle L f) * b (gridAngle L f)) / ∑ f, W (gridAngle L f)

def bulkPhase (L : ℕ) (W : (Point N → ℝ) → ℝ) (o u : Point N) :=
  angularMean L W fun θ => Real.cos (θ o - θ u)

def NearCosine (P : ι → ℕ) (K ρ : ι → ℝ) (ε : ℝ) (W : (Point N → ℝ) → ℝ) :=
  (∀ θ, 0 < W θ) ∧ ∀ θ φ : Point N → ℝ, ∀ i : Point N, (∀ o, o ≠ i → θ o = φ o) →
    |(Real.log (W φ) + spinCost P K ρ φ) - (Real.log (W θ) + spinCost P K ρ θ)| ≤ ε

theorem near_log {a b x ε : ℝ} (ha : 0 < a) (hb : 0 < b) (he : ε ≤ 1/2)
    (hd : |a / b / Real.exp x - 1| ≤ ε) :
    |Real.log a - Real.log b - x| ≤ 2*ε := by
  let y := a / b / Real.exp x
  have hy : 0 < y := by unfold y; positivity
  have hl : Real.log y = Real.log a - Real.log b - x := by
    unfold y
    rw [Real.log_div (div_pos ha hb).ne' (Real.exp_pos x).ne',
      Real.log_div ha.ne' hb.ne',Real.log_exp]
  change |y-1| ≤ ε at hd
  have hh := abs_le.mp hd
  rw [← hl,abs_le]
  constructor
  · have h₁ := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
    rw [Real.log_inv] at h₁
    have h₂ : y⁻¹ ≤ 2*ε+1 := by
      rw [inv_le_iff_one_le_mul₀ hy]
      nlinarith
    linarith
  linarith [Real.log_le_sub_one_of_pos hy]

end Torus

end Exciton
