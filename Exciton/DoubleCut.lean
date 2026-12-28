module

public import Exciton.DepthSum

/-! Combine the two Ward cancellations before taking the norm and summing over time. -/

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

variable {N : ℝ} {f : Fin n × T → Finset (Fin n × T) → ℂ}

omit [DecidableEq ι] in
theorem loop_bound (hd : G.Degree d) (hN : 0 ≤ N)
    (hc : ∀ o, Control (mixed (f o)) univ N (span (d+1)))
    (hf : ∀ o 𝒜, o ∉ 𝒜 → f o 𝒜 = 0)
    (hz : ∀ ℰ, ∀ o ∈ ℰ, (reach (root o) (loop G) ℰ).card < 2*L → ∀ 𝒜 ⊆ ℰ,
      ∑ j ∈ reach (root o) (loop G) ℰ, f j 𝒜 = 0)
    (ht : ∀ ℰ o, (reach (root o) (loop G) ℰ).card < depth o.1 → ∀ 𝒜 ⊆ ℰ,
      f o 𝒜 = 0) :
    ‖∑ o, f o univ‖ ≤ 72 * Fintype.card T * N / 2 ^ L := by
  rw [marked_sum (loop_symm G) (fun o _ A _ => hf o A) (fun E _ => hz E)]
  let B := 9 * N * (1/2:ℝ)^L
  have he (o : Fin n × T) :
      ‖subtotal (cut (root o) (loop G) (2*L) (mixed (f o))) ∅ univ‖ ≤
        B * (3/4:ℝ)^(depth o.1) := by
    let s := max (2*L) (depth o.1)
    have hh : cut (root o) (loop G) (2*L) (mixed (f o)) =
        cut (root o) (loop G) s (mixed (f o)) := by
      funext E
      by_cases hk : (reach (root o) (loop G) E).card < depth o.1
      · simp [cut,mixed_vanish _ (ht E o hk)]
      simp [cut,s,max_le_iff,le_of_not_gt hk]
    rw [hh]
    refine (explore (loop_degree hd o) (hc o) hN s).trans ?_
    unfold B s
    rw [div_eq_mul_inv,← one_div,← _root_.one_div_pow,mul_assoc (9*N)]
    exact mul_le_mul_of_nonneg_left (max_loss ..) (by positivity)
  refine (norm_sum_le ..).trans ((sum_le_sum fun o _ => he o).trans ?_)
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (depth_sum n) (show 0 ≤ B by unfold B; positivity)) (by positivity)).trans_eq ?_
  unfold B
  rw [_root_.one_div_pow]
  ring


end Cascade

end Exciton
