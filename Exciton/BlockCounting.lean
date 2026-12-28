module

public import Exciton.BlockPay
public import Exciton.LieWeight

/-! The cost through a contact depends only on the overlap count. -/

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
variable {N : E → Finset E} {Δ : ℕ} {T : Finset E} {e : E}
open scoped MatrixOrder
variable {P₀ H₀ : E → Mat I} {γ : ℝ}

omit [Fintype I] [DecidableEq I] in
theorem Cover.swap_sum (h : Cover N) (H₀ : E → Mat I) :
    (∑ j, ∑ i ∈ N j, H₀ i) = ∑ j, ∑ _i ∈ N j, H₀ j := by
  classical
  have eq (i : E) : N i = univ.filter (fun j => i ∈ N j) := by
    ext j
    exact ⟨fun hj => mem_filter.mpr ⟨mem_univ _,h.swap _ _ hj⟩,
      fun hj => h.swap _ _ (mem_filter.mp hj).2⟩
  calc
    _ = ∑ j, ∑ i, if i ∈ N j then H₀ i else 0 := by simp
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => by rw [← sum_filter,← eq]

theorem incidence_bound (hd : ∀ e, (N e).card ≤ Δ) (H₀ : E → Mat I) (hh : ∀ j, 0 ≤ H₀ j) :
    (∑ j, ∑ _i ∈ N j, H₀ j) ≤ (Δ:ℝ) • ∑ j, H₀ j := by
  rw [smul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [sum_const,← Nat.cast_smul_eq_nsmul ℝ]
  exact smul_le_smul_of_nonneg_right (by exact_mod_cast hd j) (hh j)

theorem Cover.combined (h : Cover N) (hd : ∀ e, (N e).card ≤ Δ)
    (H₀ : E → Mat I) (hh : ∀ j, 0 ≤ H₀ j) :
    (∑ j, ∑ i ∈ N j, (H₀ i + H₀ j)) ≤ (2*Δ:ℝ) • ∑ j, H₀ j := by
  simp only [sum_add_distrib,two_mul,add_smul,h.swap_sum H₀]
  exact add_le_add (incidence_bound hd _ hh) (incidence_bound hd _ hh)


end Circuit

end Exciton
