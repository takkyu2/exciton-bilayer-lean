module

public import Exciton.ReservoirCompare

/-! Normalize the number source by the square root of twice the reservoir variance. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Reservoir

open Filter Topology
variable {t u r s b c B a F L H K ε : ℝ} {n m k : ℕ} {z w : ℂ}

variable {T : Type} [Fintype T] {f : T → Data} {q : T → ℝ}
  {D : Data} {V ω δ η W : ℝ}

def width (f : T → Data) (t : ℝ) := Real.sqrt (2*bulkVar f t)
def ratio (L B H : ℝ) := 4*L/seed L B H
def normalized (D : Data) (f : T → Data) (t : ℝ) (z : ℂ) :=
  transform D f t (z/(width f t:ℂ))

theorem ratio_pos (hl : 0 < L) (B H : ℝ) : 0 < ratio L B H :=
  div_pos (by positivity) (seed_pos ..)

namespace Cell
variable (h : Cell D f q b B W V ω K L)
include h

theorem width_pos (t : ℝ) : 0 < width f t :=
  Real.sqrt_pos_of_pos (mul_pos (by norm_num) (h.positive t))

theorem width_eq (t : ℝ) : width f t^2 = 2*bulkVar f t :=
  Real.sq_sqrt (mul_nonneg (by norm_num) (h.positive t).le)

theorem width_upper (t : ℝ) : width f t^2 ≤ 2*L*V := by
  rw [h.width_eq]
  linarith [h.bulk_upper t]

theorem volume_le (ht : |t| ≤ H) : V ≤ ratio L B H * width f t^2 := by
  have hp := h.L_pos
  have hs := seed_pos L B H
  rw [ratio,div_mul_eq_mul_div,le_div_iff₀ hs,h.width_eq]
  linarith [mul_le_mul_of_nonneg_left (h.bath.fluctuations h.upper ht).1 hp.le,
    mul_le_mul_of_nonneg_left h.many hs.le]

theorem volume_ratio (ht : |t| ≤ H) : V / width f t^2 ≤ ratio L B H :=
  (div_le_iff₀ (pow_pos (h.width_pos t) 2)).mpr (h.volume_le ht)

theorem core_ratio (ht : |t| ≤ H) : W / width f t ≤ Real.sqrt (K*ratio L B H) := by
  have hp := h.width_pos t
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (mul_nonneg h.K_ge (ratio_pos h.L_pos B H).le),div_pow,
    div_le_iff₀ (by positivity),mul_assoc]
  exact h.compare.trans (mul_le_mul_of_nonneg_left (h.volume_le ht) h.K_ge)

theorem shape (t : ℝ) (z : ℂ) :
    Data.gauss (bulkVar f t) (z/(width f t:ℂ)) = Complex.exp (z^2/4) := by
  have hp := (h.positive t).ne'
  rw [Data.gauss,div_pow,← Complex.ofReal_pow,h.width_eq,Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  congr 1
  have he : (bulkVar f t:ℂ) ≠ 0 := by exact_mod_cast hp
  field_simp
  ring

end Cell

end Reservoir

end Exciton
