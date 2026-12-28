module

public import Exciton.CragFit

/-! All suffixes in a completed earlier layer may precede the next weighted covariance. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {l m : List E}


variable {t : List E}

theorem cov_difference (h : ∀ x, cov (l++m) (W x) = W (cov (l++m) x))
    (h' : ∀ x, cov l (W x) = W (cov l x)) (x : E) : cov m (W x) = W (cov m x) := by
  have he := h x
  rw [cov_append,LinearMap.add_apply,LinearMap.add_apply,h',map_add] at he
  exact add_right_cancel he

theorem Frame.future (h : Frame (l++m++t))
    (hh : ∀ u v, m = u++v → ∀ x, cov (l++u) (W x) = W (cov (l++u) x))
    (ht : Fits W (cov t) d) (hd : d^2 ≤ 1) : Safe W (cov t) m d := by
  intro u v he
  have hu := hh u v he
  have hv := hh m [] (List.append_nil _).symm
  rw [he,← List.append_assoc] at hv h
  rw [List.append_assoc] at h
  rw [← cov_append]
  exact h.suffix.merge_fit (cov_difference hv hu) hd ht

end Exciton.Glaze
