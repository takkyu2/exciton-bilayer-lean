module

public import Exciton.LieTotal

/-! Quantitative convergence of the extensive expansion, uniformly per contact. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Circuit

open Weak Virtual
open scoped ComplexOrder ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B C D P Q S : Mat I} {W : Matrix I J ℂ} {a b c d t : ℝ}
variable {E : Type} [Fintype E] {R V F : E → Mat I}
variable [DecidableEq E] {N : E → Finset E} {Δ : ℕ} {T : Finset E} {e : E}

theorem Interaction.truncation (h : Interaction A R V N Δ a b)
    (ht : 2*a*Δ*|t| ≤ 1/2) (k : ℕ) :
    ‖actBy (t • ∑ i, R i) (A + t • ∑ e, V e) - A - ∑ n ∈ range k, layer A R V t n‖ ≤
      2 * (Fintype.card E * (b * |t|)) * (2*a*Δ*|t|)^k := by
  let q := 2*a*Δ*|t|
  let w := (Fintype.card E:ℝ) * (b * |t|)
  have ha := h.nonneg
  have hb := h.size
  have hq : 0 ≤ q := by unfold q; positivity
  have hw : 0 ≤ w := by unfold w; positivity
  have hs : HasSum (fun n => layer A R V t (n+k))
      (actBy (t • ∑ i, R i) (A + t • ∑ e, V e) - A - ∑ n ∈ range k, layer A R V t n) := by
    rw [hasSum_nat_add_iff,sub_add_cancel]; exact layers _ _ _ _
  have hg := (hasSum_geometric_of_lt_one hq (ht.trans_lt (by norm_num))).mul_left (w*q^k)
  apply (hs.norm_le_of_bounded hg (fun n => (h.cost t (n+k)).trans_eq ?_)).trans
  · have hx : (1-q)⁻¹ ≤ 2 := by
      have hu : q ≤ 1/2 := ht
      rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-q)]; linarith
    change w*q^k*_ ≤ 2*w*q^k
    rw [mul_assoc 2 w, mul_comm 2]
    gcongr
  change w*q^(n+k) = w*q^k*q^n
  rw [pow_add]; ring

omit [DecidableEq E] in
theorem layers_two (A : Mat I) (R V : E → Mat I) (t : ℝ) :
    ∑ n ∈ range 2, layer A R V t n =
      t • ∑ e, first A R V e + t^2 • secondTerm (∑ i, R i) A (∑ e, V e) := by
  have hh (n : ℕ) : layer A R V t n =
      piece (∑ i, R i) (∑ e, V e) (linearTerm (∑ i, R i) A (∑ e, V e)) t n := by
    simp only [layer,packet_sum,piece,first_sum,smul_sum,← sum_add_distrib,nest_sum]
  rw [sum_range_succ,sum_range_succ,sum_range_zero,zero_add,hh,hh,second_avg,← first_sum]
  simp only [piece,nest_outer,nest_zero]
  norm_num [monomial,Nat.factorial]
  module


end Circuit

end Exciton
