module

public import Exciton.EchoReal

/-! Two telescoping sums give the global bilinear estimate without a dimension loss. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Knots

variable {I : Type} [DecidableEq I] {F : (I → ℝ) → ℝ} {K : I → I → ℝ}

variable [Fintype I]

theorem from_one {g : (I → ℝ) → ℝ} {u c : I → ℝ}
    (h : ∀ x i, |g (x+Pi.single i (u i)) - g x| ≤ c i) (x : I → ℝ) :
    |g (x+u)-g x| ≤ ∑ i, c i := by
  have hi (S : Finset I) :
      |g (x+∑ i ∈ S, Pi.single i (u i))-g x| ≤ ∑ i ∈ S, c i := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S he ih =>
      rw [sum_insert he,sum_insert he,add_comm (Pi.single i (u i) : I → ℝ),← add_assoc]
      exact (abs_sub_le _ _ _).trans (add_le_add (h _ i) ih)
  have ht : ∑ i, Pi.single i (u i) = u := by
    funext i
    rw [Finset.sum_apply,sum_eq_single i]
    · simp
    · exact fun _ _ h => Pi.single_eq_of_ne h.symm _
    simp
  simpa only [ht] using hi univ

theorem FlatBound.bilinear (h : FlatBound F K) (x u v : I → ℝ) :
    |diff F (x+v) u - diff F x u| ≤ ∑ i, ∑ j, K i j * |u i| * |v j| := by
  rw [diff_swap]
  refine from_one (g:=fun x => diff F x v) ?_ x
  intro y i
  rw [diff_swap]
  exact from_one (g:=fun x => diff F x (Pi.single i (u i)))
    (fun z j => h.all z i j (u i) (v j)) y

omit [DecidableEq I] in
theorem weighted_bound {A B : I → ℝ} {L : ℝ}
    (hk : ∀ i j, 0 ≤ K i j) (hr : ∀ i, ∑ j, K i j ≤ L) (hc : ∀ j, ∑ i, K i j ≤ L) :
    ∑ i, ∑ j, K i j * |A i| * |B j| ≤ L/2 * (∑ i, A i^2) + L/2 * ∑ j, B j^2 := by
  calc
    _ ≤ ∑ i, ∑ j, (K i j * (A i^2/2) + K i j * (B j^2/2)) := by
      refine sum_le_sum (fun i _ => sum_le_sum fun j _ => ?_)
      have hx := sq_nonneg (|A i|-|B j|)
      rw [sub_sq,sq_abs,sq_abs] at hx
      linarith [mul_le_mul_of_nonneg_left hx (hk i j)]
    _ ≤ _ := by
      simp only [sum_add_distrib]
      refine add_le_add ?_ ?_
      · rw [mul_sum]
        refine sum_le_sum fun i _ => ?_
        rw [← sum_mul]
        exact (mul_le_mul_of_nonneg_right (hr i) (by positivity : 0 ≤ A i^2/2)).trans_eq (by ring)
      rw [sum_comm,mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right (hc j) (by positivity : 0 ≤ B j^2/2)).trans_eq (by ring)

end Knots

end Exciton
