module

public import Exciton.Signals

/-! Any eigenvector with eigenvalue above one half is annihilated by the marked charge. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Cascade

open Cold Magnet Virtual Circuit Defect Thermal Embed Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {I T ι : Type} [Fintype I] [DecidableEq I] [Fintype T] [DecidableEq T]
    [Fintype ι] [DecidableEq ι] {n d L : ℕ} {G : Links T ι}
    {A B X : Mat I} {M Q : Fin n → Mat I}

variable {V : (T → ℂ) → Mat I} {p : Fin n × T} {S : Finset (Fin n × T)}

variable {Q₀ : T → Mat I}

open Filter Topology

def testVec (x : I → ℂ) (i : I) : Mat I →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M => (M *ᵥ x) i
    map_add' := fun _ _ => by simp [Matrix.add_mulVec]
    map_smul' := fun _ _ => by simp [Matrix.smul_mulVec]
  }

theorem power_vec {x : I → ℂ} {r : ℝ} (ha : A *ᵥ x = r • x) (n : ℕ) :
    A^n *ᵥ x = (r^n) • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,← mulVec_mulVec,ha,mulVec_smul,ih,smul_smul,pow_succ']

theorem spectrum {x : I → ℂ} {r : ℝ}
    (ha : A *ᵥ x = r • x) (hr : 1 < 2*r)
    (h : ∀ ℓ : Mat I →L[ℂ] ℂ, ∃ C : ℝ, ∀ n : ℕ, 0 < n →
      ‖ℓ (B * A^n)‖ ≤ C * ((n:ℝ) / 2^n)) : B *ᵥ x = 0 := by
  funext i
  obtain ⟨C,hC⟩ := h (testVec x i)
  have hp : 0 < r := by linarith
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt 1 hr).const_mul C
  rw [mul_zero] at ht
  refine norm_le_zero_iff.mp (ge_of_tendsto ht ?_)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have he := hC n hn
  change ‖((B*A^n) *ᵥ x) i‖ ≤ _ at he
  rw [← mulVec_mulVec,power_vec ha,mulVec_smul,Pi.smul_apply,norm_smul,
    Real.norm_of_nonneg (by positivity)] at he
  change ‖(B *ᵥ x) i‖ ≤ C * ((n:ℝ)^1 / (2*r)^n)
  rw [pow_one,mul_pow,← mul_div_assoc C,
    le_div_iff₀ (by positivity),mul_comm]
  rw [← mul_div_assoc] at he
  rw [le_div_iff₀ (by positivity)] at he
  exact (le_of_eq (by ring)).trans he

end Cascade

end Exciton
