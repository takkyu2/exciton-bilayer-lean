module

public import Exciton.NacreMass

/-! Strict positivity of every reflected charge arc, before summing the mesh. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Glide

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

namespace Shape
variable (hf : Shape f M δ R)
include hf

open MeasureTheory
open scoped ComplexOrder

omit hf in
theorem on_arc (hr : ∀ z, conj (f z) = f (conj z)) (b : ℝ) :
    conj (arc f b 0) = arc f b 0 := by
  have he (y : ℝ) : conj (f (0+y*Complex.I)) = f (0+(-y:ℝ)*Complex.I) := by
    simp [hr,neg_mul]
  have hi : conj (arc f b 0) = ∫ y in -b..b, conj (f (0+y*Complex.I)) := by
    simp only [arc,Complex.ofReal_zero,intervalIntegral,integral_conj,map_sub]
  rw [hi]
  simp_rw [he]
  simpa [arc] using intervalIntegral.integral_comp_neg
    (fun y : ℝ => f (0+y*Complex.I)) (a:=-b) (b:=b)

theorem arc_strict (h₀ : 0 < f 0) (hr : ∀ z, conj (f z) = f (conj z))
    (hn : 128*(1+Real.pi*R) ≤ δ*M) : 0 < arc f (Real.pi*R) 0 := by
  refine Complex.pos_iff.mpr ⟨?_,(Complex.conj_eq_iff_im.mp (on_arc hr _)).symm⟩
  have ht := (Complex.abs_re_le_norm _).trans (hf.arc_bottom h₀ hn hf.self hf.smooth)
  rw [Complex.sub_re,Complex.ofReal_re] at ht
  have ha := mul_pos (area_pos hf.positive hf.arc_radius) (Real.exp_pos hf.bottom)
  nlinarith [(abs_le.mp ht).1,hf.small]

end Shape


end Glide

end Exciton
