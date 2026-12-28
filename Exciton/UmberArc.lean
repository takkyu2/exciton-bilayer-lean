module

public import Exciton.UmberLine

/-! Transfer reflection to the unshifted charge arcs and to the value at the stationary point. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Glide

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

open MeasureTheory

theorem arc_reflected (hr : ∀ z, conj (f z) = g (conj z)) (b : ℝ) :
    conj (arc f b 0) = arc g b 0 := by
  have he (y : ℝ) : conj (f (0+y*Complex.I)) = g (0+(-y:ℝ)*Complex.I) := by
    simp [hr,neg_mul]
  have hi : conj (arc f b 0) = ∫ y in -b..b, conj (f (0+y*Complex.I)) := by
    simp only [arc,Complex.ofReal_zero,intervalIntegral,integral_conj,map_sub]
  rw [hi]
  simp_rw [he]
  simpa [arc] using intervalIntegral.integral_comp_neg
    (fun y : ℝ => g (0+y*Complex.I)) (a:=-b) (b:=b)

theorem same_bottom (hf : Shape f M δ R) (hg : Shape g M δ R) (he : f = g) :
    hf.bottom = hg.bottom := by
  subst g
  rfl


end Glide

end Exciton
