module

public import Exciton.LieScope

/-! Operator norm sums through a specified region, independent of the size of the system. -/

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

def incident (A : Mat I) (R V : E → Mat I) (t : ℝ) (U : Finset E) (n : ℕ) (e : E) :=
  ∑ u : Fin n → E with ¬ Disjoint (used e u) U, ‖packet R (V e) (first A R V e) t u‖

theorem Interaction.missed (h : Interaction A R V N Δ a b) (hk : Cover N)
    (n : ℕ) (ht : e ∉ wave N n T) :
    incident A R V t T n e = 0 := by
  unfold incident
  apply sum_eq_zero
  intro u hu
  have hp := h.scope hk ((h.hop e).stacked (h.vanish e) (n:ℝ)) n u T ht
  have he := not_not.mp (mt hp (mem_filter.mp hu).2)
  rw [packet,he,smul_zero,norm_zero]

theorem Interaction.density (h : Interaction A R V N Δ a b) (hk : Cover N)
    (t : ℝ) (T : Finset E) (n : ℕ) :
    (∑ e, incident A R V t T n e) ≤
      T.card * (b * |t|) * (2*a*(Δ:ℝ)^2*|t|)^n := by
  have ha := h.nonneg
  have hb := h.size
  rw [← sum_subset (subset_univ (wave N n T)) (f:=incident A R V t T n)
    (fun e _ he => h.missed hk n he)]
  calc
    _ ≤ ∑ _e ∈ wave N n T, b * |t| * (2*a*Δ*|t|)^n := by
      refine sum_le_sum fun e _ => ?_
      refine le_trans ?_ (h.packet_le (h.hop e) (h.vanish e) (h.v_norm e) (h.d_norm e) t n)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => norm_nonneg _)
    _ = (wave N n T).card * (b * |t| * (2*a*Δ*|t|)^n) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ((T.card*Δ^n : ℕ) : ℝ) * (b * |t| * (2*a*Δ*|t|)^n) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast wave_size h.degree n T
    _ = _ := by push_cast; simp only [mul_pow]; ring


end Circuit

end Exciton
