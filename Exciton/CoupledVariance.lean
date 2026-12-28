module

public import Exciton.CoupledMean

/-! Thermal mean-square errors for total magnetization and both signs of the staggered ladder. -/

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

def scatterSq (H B : Mat I) := average H (Bᴴ * B)

theorem scatter_ge (hh : H.IsHermitian) (B : Mat I) : 0 ≤ scatterSq H B :=
  positive hh (posSemidef_conjTranspose_mul_self _).nonneg

def drift (n : ℕ) (v : ℝ) := mag n - v • (1:Mat (Pair n))
def noise (n : ℕ) (g : ℝ) := 2 * Real.log (n+1:ℝ) / g + (n+1)

theorem drift_adj (n : ℕ) (v : ℝ) : (drift n v).IsHermitian := by
  rw [drift,IsHermitian,conjTranspose_sub,(mag_adj n).eq,conjTranspose_smul,star_trivial,
    conjTranspose_one]

theorem cost_square (n : ℕ) (v : ℝ) :
    (stepUp n)ᴴ * stepUp n + stepUp n * (stepUp n)ᴴ + (2:ℝ) • ((drift n v)ᴴ * drift n v) =
      (2:ℝ) • (cost n v + (n+1:ℝ) • (1:Mat (Pair n))) := by
  have h₁ : (stepUp n)ᴴ * stepUp n = cas n - mag n * mag n - mag n := by rw [cas]; abel
  have h₂ : stepUp n * (stepUp n)ᴴ = cas n - mag n * mag n + mag n := by rw [cas_back]; abel
  rw [h₁,h₂,(drift_adj n v).eq,cost,drift]
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
    Matrix.mul_one]
  module

theorem concentration (hg : 0 < g) (hv : 0 ≤ v) (hv' : v ≤ n) :
    let H := gas n v g
    scatterSq H (stepUp n) + scatterSq H (stepUp n)ᴴ + 2 * scatterSq H (drift n v) ≤
      2 * noise n g := by
  let H := gas n v g
  have he := congrArg (average H) (cost_square n v)
  simp only [map_add,map_smul,smul_eq_mul,H,normal (gas_pos hg.le hv hv'),mul_one] at he
  simp only [scatterSq,conjTranspose_conjTranspose]
  rw [he,noise]
  have h := cost_estimate hg hv hv'
  linarith

end Coupled

end Exciton
