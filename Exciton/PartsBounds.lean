module

public import Exciton.DistinctParts

/-! From the bare contact parity and the local gap to a uniform many-component form estimate. -/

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

namespace Parts
variable (h : Parts A H₀ P₀ V N Δ γ b)
include h

omit [Fintype E] in
theorem apart {i j : E} (hi : i ∉ N j) :
    Commute (h.generator i) (H₀ j) ∧ Commute (h.generator i) (V j) := by
  have hj : j ∉ N i := fun hj => hi (h.cover.swap _ _ hj)
  exact ⟨(h.well i).pivot_commutes (h.pair i j) (h.away _ _ hj).1.symm,
    (h.well i).pivot_commutes (h.away _ _ hi).1 (h.away _ _ hi).2⟩

omit [Fintype E] in
theorem high_bound (i : E) : ‖first A h.generator V i‖ ≤ b := by
  have hn := (h.well i).cut.flip.norm_le
  rw [h.leading]
  exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hn).trans
    ((norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hn).trans (h.bounded i))))

omit [Fintype E] in
theorem bounds : Interaction A h.generator V N Δ (2*b/γ) b := by
  refine ⟨⟨div_nonneg (mul_nonneg (by norm_num) h.size) h.positive.le,
    ?_,h.degree,fun i => (h.well i).pivot_norm (h.bounded i)⟩,
    h.size,fun _ _ hi => (h.apart hi).2,?_,h.bounded,h.high_bound⟩
  · intro i j hj
    have ht := h.apart hj
    exact ((h.well i).pivot_commutes ht.1.symm ht.2.symm).symm
  intro i j hj
  have ht := h.apart hj
  have hm := (Commute.one_right _).sub_right
    ((h.well i).projection_commutes ht.1.symm).symm
  rw [h.leading]
  exact (hm.mul_right ht.2).mul_right hm

theorem guard [DecidableEq E] (ht : |t| ≤ 1) (hr : 2*(2*b/γ)*Δ*|t| ≤ 1/2) :
    Guard (converted A h.generator V t - (A + t^2 • ∑ e, h.effective e))
      ((premium (2*b/γ) b Δ * |t|) • defects P₀ +
        (Fintype.card E * (overhead (2*b/γ) b Δ*|t|^3)) • (1:Mat I)) := by
  rw [← h.compressed]
  exact h.bounds.suppressed h.cover (fun i => (h.well i).cut) h.cuts h.leading ht hr

end Parts


end Circuit

end Exciton
