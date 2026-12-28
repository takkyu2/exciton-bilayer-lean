module

public import Exciton.CoupledBias

/-! Thermal mean-square control of the difference as well as the sum of the longitudinal spins. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Coupled

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {n k m : ℕ} {t s b c u : ℝ} {z w : ℂ}

open Thermal Defect
variable {v g : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]
  {A B D H P Q V : Mat I} {r a : ℝ}

theorem noise_ge (n : ℕ) (hg : 0 ≤ g) : 0 ≤ noise n g := by
  have hl : 0 ≤ Real.log (n+1:ℝ) := Real.log_nonneg (by simp)
  unfold noise
  positivity

theorem drift_cost (hg : 0 < g) (hv : 0 ≤ v) (hv' : v ≤ n) :
    scatterSq (gas n v g) (drift n v) ≤ noise n g := by
  have h := concentration hg hv hv'
  dsimp only at h
  linarith [scatter_ge (gas_adj n v g) (stepUp n),scatter_ge (gas_adj n v g) (stepUp n)ᴴ]

theorem bias_cost (hg : 0 < g) (hv : 0 < v) (hv' : v ≤ n) :
    scatterSq (gas n v g) (biasZ n) ≤ 32 * (n+1:ℝ)^2 * noise n g / v^2 := by
  let H := gas n v g
  have hh := gas_adj n v g
  have h₁ : ‖sumUp n‖ ≤ 4*(n+1:ℝ) := by linarith [axis_sum n]
  have h₂ : ‖(sumUp n)ᴴ‖ ≤ 4*(n+1:ℝ) := by rwa [l2_opNorm_conjTranspose]
  have h₃ : ‖(2:ℝ) • biasZ n‖ ≤ 4*(n+1:ℝ) := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith [axis_bias n]
  have hb : scatterSq H ((2*v) • biasZ n) ≤ 4 * ((4*(n+1:ℝ))^2 * (2*noise n g)) := by
    rw [split_identity,scatter_neg]
    apply le_trans (scatter_three hh _ _ _)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply le_trans (add_le_add (add_le_add (scatter_mul hh h₂ _) (scatter_mul hh h₁ _))
      (scatter_mul hh h₃ _))
    rw [← mul_add,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have h := concentration hg hv.le hv'
    dsimp only at h
    linarith [scatter_ge hh (drift n v)]
  rw [scatter_smul] at hb
  rw [le_div_iff₀ (by positivity : 0 < v^2)]
  unfold H at hb
  linarith

def loss (n : ℕ) (v g : ℝ) := 2*(noise n g + 32*(n+1:ℝ)^2*noise n g/v^2)
def dev (Z : Mat I) (v : ℝ) := (2:ℝ) • Z - v • (1 : Mat I)

theorem each_cost (hg : 0 < g) (hv : 0 < v) (hv' : v ≤ n) :
    scatterSq (gas n v g) (dev (leftZ n) v) ≤ loss n v g ∧
    scatterSq (gas n v g) (dev (rightZ n) v) ≤ loss n v g := by
  have hl : dev (leftZ n) v = drift n v + biasZ n := by
    rw [dev,drift,biasZ,mag,two_smul]; abel
  have hr : dev (rightZ n) v = drift n v - biasZ n := by
    rw [dev,drift,biasZ,mag,two_smul]; abel
  have he := mul_le_mul_of_nonneg_left (add_le_add (drift_cost hg hv.le hv')
    (bias_cost hg hv hv')) (by norm_num : (0:ℝ) ≤ 2)
  rw [hl,hr]
  exact ⟨(scatter_add (gas_adj n v g) _ _).trans he,(scatter_sub (gas_adj n v g) _ _).trans he⟩

end Coupled

end Exciton
