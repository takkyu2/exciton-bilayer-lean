module

public import Exciton.SpireSaddle

/-! Minimizing over the number source preserves control of the angular second difference. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Glide

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

variable {E : Type} [AddCommGroup E] {F : E → ℂ → ℂ} {v : E} {D : ℝ}

theorem saddle_bend (hf : ∀ t, Shape (F t) M δ R) (hD : 0 ≤ D)
    (ho : ∀ z : ℂ, ‖z‖ ≤ 2 → ∀ t,
      |height (F (t+v)) z + height (F (t-v)) z - 2*height (F t) z| ≤ D)
    (t : E) :
    |(hf (t+v)).bottom + (hf (t-v)).bottom - 2*(hf t).bottom| ≤ 17*D := by
  have ht : ∀ z : ℂ, ‖z‖ ≤ 2 → ∀ t,
      |height (F (t+ -v)) z + height (F (t- -v)) z - 2*height (F t) z| ≤ D := by
    intro z hz s
    rw [← sub_eq_add_neg,sub_neg_eq_add,add_comm]
    exact ho z hz s
  have hl := saddle_loss hf hD ho t
  have hr := saddle_loss hf hD ht t
  rw [← sub_eq_add_neg] at hr
  have hm := abs_le.mp (ho (hf t).center
    (by rw [Complex.norm_real,Real.norm_eq_abs]; linarith [(hf t).central]) t)
  have nh (s) : (hf s).bottom ≤ height (F s) (hf t).center :=
    (le_add_of_nonneg_right (div_nonneg (mul_nonneg (hf s).positive.le (sq_nonneg _))
      (by norm_num))).trans ((hf s).rise (hf t).central)
  have he : (hf t).bottom = height (F t) (hf t).center := rfl
  rw [abs_le]
  constructor <;> linarith [nh (t+v),nh (t-v)]

end Glide

end Exciton
