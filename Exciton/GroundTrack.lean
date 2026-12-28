module

public import Exciton.GroundTangent
public import Exciton.EigenCurve
public import Exciton.FluxSeparation

/-! Canonical Hamiltonian as a two-sided drift and the vanishing first derivative. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace EdgeLimit

open Cold Magnet Filter Topology Winding
open scoped ComplexOrder ComplexConjugate ContDiff
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {g : Net X E}
    {m : ℕ} {U : ℝ} {A B : E → ℝ} {M : Mat (Fixed X m)}

def track (g : Net X E) (m : ℕ) (U : ℝ) (A : E → ℝ) := -path g m U A

theorem track_self (g : Net X E) (m : ℕ) (U : ℝ) (A : E → ℝ) (s : ℝ) :
    (track g m U A s).IsHermitian := by simp [IsHermitian,track,Winding.path]

theorem track_smooth (g : Net X E) (m : ℕ) (U : ℝ) (A : E → ℝ) :
    ContDiff ℝ ∞ (track g m U A) := (path_smooth ..).neg

theorem physical (hg : Proper g) (m : ℕ) (U : ℝ) (A B : E → ℝ) (s : ℝ)
    (R : Mat (Fixed X m)) :
    H g m U (s • A) (s • B) *ᵥ flat R =
      flat (applyH (observations X m) U (track g m U A s) (track g m U B s) R) := by
  rw [← neg_inj,← neg_mulVec,generator_eq hg]
  simp only [generator,add_mulVec,smul_mulVec,sum_mulVec,flat_cross,conjTranspose_one,
    one_mul,mul_one,drift_adj,O_adj,applyH,track,Winding.path,Pi.neg_apply,observations,
    Matrix.neg_mul,Matrix.mul_neg,flat_sub,flat_smul,flat_neg,flat_add,flat_sum]
  abel

def lowestAt (g : Net X E) (m : ℕ) (U : ℝ) (A B : E → ℝ) (s : ℝ) :=
  groundEnergy g m U (s • A) (s • B)

theorem reversal (hg : Proper g) (hm : m ≤ Fintype.card X)
    (U : ℝ) (A B : E → ℝ) (s : ℝ) :
    lowestAt g m U A B (-s) = lowestAt g m U A B s := by
  have h := free_limit g hm U ((-s) • A) ((-s) • B)
  refine tendsto_nhds_unique (f:=fun β => free g m U β (s • A) (s • B)) ?_
    (free_limit g hm U (s • A) (s • B))
  apply h.congr
  intro β
  rw [free,free,neg_smul,neg_smul,Z_even hg]

theorem stationary (hg : Proper g) (hm : m ≤ Fintype.card X)
    (U : ℝ) (A B : E → ℝ) :
    deriv (lowestAt g m U A B) 0 = 0 := by
  have h := deriv_comp_neg (lowestAt g m U A B) 0
  simp only [reversal hg hm,neg_zero] at h
  linarith


end EdgeLimit

end Exciton
