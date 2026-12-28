module

public import Exciton.SpinMute

/-! A simultaneous size and time threshold yields a summable factor uniform in the number of slices. -/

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

variable {ℰ 𝒜 𝒟 : Finset (Fin n × T)} {o : Fin n × T} {j k : Fin n} {a : T}
open Classical

theorem depth_sum (n : ℕ) : ∑ j : Fin n, (3/4:ℝ)^(depth j) ≤ 8 := by
  have h (j : Fin n) : (3/4:ℝ) ^ depth j ≤
      (3/4:ℝ)^j.val + (3/4:ℝ)^j.rev.val := by
    unfold depth
    rw [show j.rev.val = n-1-j.val by rw [Fin.val_rev]; omega]
    rcases le_total j.val (n-1-j.val) with h|h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (by positivity)
    rw [min_eq_right h]
    exact le_add_of_nonneg_left (by positivity)
  have he : ∑ j : Fin n, (3/4:ℝ)^j.rev.val = ∑ j : Fin n, (3/4:ℝ)^j.val :=
    Equiv.sum_comp (⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩ : Fin n ≃ Fin n) (fun j => (3/4:ℝ)^j.val)
  refine (sum_le_sum fun j _ => h j).trans ?_
  rw [sum_add_distrib,he,Fin.sum_univ_eq_sum_range (fun j => (3/4:ℝ)^j)]
  linarith [geom_sum_mul (3/4:ℝ) n,show 0 ≤ (3/4:ℝ)^n by positivity]

theorem max_loss (L d : ℕ) :
    (1/2:ℝ)^max (2*L) d ≤ (1/2:ℝ)^L * (3/4:ℝ)^d := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm d, pow_mul (3/4:ℝ) 2 d]
  calc
    _ ≤ (1/2:ℝ)^(L*2 + d) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ ≤ _ := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
        (by norm_num : (1/2:ℝ) ≤ (3/4:ℝ)^2) _) (by positivity)


end Cascade

end Exciton
