module

public import Exciton.CalmCost
public import Exciton.CalmMean

/-! From the mean alignment cost to a specified edge using translation covariance up to a uniform error. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
variable {K ρ : ι → ℝ} {ε : ℝ} {L : ℕ} {W : (Point N → ℝ) → ℝ}

theorem averaged_cost (P : ι → ℕ) (L : ℕ) [NeZero L] (hw : ∀ θ, 0 < W θ) (K : ι → ℝ) :
    angularMean L W (spinCost P K 0) =
      ∑ o, ∑ i, K i * (1 - bulkPhase L W o (tip (o,i))) := by
  have he : spinCost (N:=N) P K 0 =
      fun θ => ∑ o, ∑ i, K i * defectAngle o (tip (o,i)) θ := by
    funext θ
    simp only [spinCost,Pi.zero_apply,mul_zero,sub_zero,defectAngle]
  rw [he,angular_sum L W (fun o θ => ∑ i, K i * defectAngle o (tip (o,i)) θ)]
  refine sum_congr rfl fun o _ => ?_
  rw [angular_sum L W (fun i θ => K i * defectAngle o (tip (o,i)) θ)]
  exact sum_congr rfl fun i _ => by rw [angular_mul,bond_averaged _ hw]

omit [∀ i, NeZero (P i)] in
theorem edge_bound [NeZero L] {δ α : ℝ} (hw : ∀ θ, 0 < W θ) (hK : ∀ i, 0 ≤ K i)
    (he : angularMean L W (spinCost P K 0) ≤ Fintype.card (Point N) * α)
    (o : Point N) (i : ι) (ht : ∀ u, bulkPhase L W u (tip (u,i)) ≤
      bulkPhase L W o (tip (o,i)) + δ) :
    K i * (1 - bulkPhase L W o (tip (o,i)) - δ) ≤ α := by
  have hp : 0 < (Fintype.card (Point N):ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hp
  refine le_trans ?_ he
  rw [averaged_cost _ _ hw]
  have hh (u : Point N) :
      K i * (1 - bulkPhase L W o (tip (o,i)) - δ) ≤
        ∑ j, K j * (1 - bulkPhase L W u (tip (u,j))) := by
    apply (mul_le_mul_of_nonneg_left (by linarith [ht u] :
      1 - bulkPhase L W o (tip (o,i)) - δ ≤ 1 - bulkPhase L W u (tip (u,i))) (hK i)).trans
    exact single_le_sum (f:=fun j => K j * (1 - bulkPhase L W u (tip (u,j))))
      (fun j _ => mul_nonneg (hK j) (bond_nonneg _ hw u _)) (mem_univ i)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum fun u (_ : u ∈ univ) => hh u

end Torus

end Exciton
