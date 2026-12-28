module

public import Exciton.ReservoirFar

/-! Gluing the central disk to the full Fourier strip, with the fixed gap exp(-1/6). -/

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

def wall (K L B H : ℝ) :=
  Real.sqrt (((K+L)*ratio L B H + 1/6)/(penalty L B (H+1)/(2*L))+1)

def slack := Real.exp (-(1/6:ℝ)) - Real.exp (-(15/64:ℝ))

theorem slack_pos : 0 < slack := sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))

def Outer (D : Data) (f : T → Data) (t : ℝ) :=
  ∀ z : ℂ, |z.re| ≤ 1/4 → 1 ≤ |z.im| → |z.im| ≤ Real.pi*width f t →
    ‖normalized D f t z‖ ≤ Real.exp (-(1/6:ℝ))

theorem exponent_upper (hx : |z.re| ≤ 1/4) (hy : 1 ≤ |z.im|) :
    ‖Complex.exp (z^2/4)‖ ≤ Real.exp (-(15/64:ℝ)) := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have he := pow_le_pow_left₀ zero_le_one hy 2
  rw [sq_abs] at hh he
  rw [Complex.norm_exp,Real.exp_le_exp,sq,show (4:ℂ) = ((4:ℝ):ℂ) by norm_num,
    Complex.div_ofReal_re,Complex.mul_re]
  linarith

theorem tail_cost (hl : 0 < L) (hh : wall K L B H ≤ ‖z‖) (hx : |z.re| ≤ 1) :
    (K+L)*ratio L B H - penalty L B (H+1)/(2*L)*z.im^2 ≤ -(1/6) := by
  have hp := penalty_pos hl B (H+1)
  have hr (x : ℝ) : x ≤ Real.sqrt x ^ 2 := by
    rcases le_total x 0 with he|he
    · exact he.trans (sq_nonneg _)
    exact (Real.sq_sqrt he).ge
  unfold wall at hh
  have hs := (hr _).trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2)
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at hs
  have he := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at he
  have ht : ((K+L)*ratio L B H + 1/6)/(penalty L B (H+1)/(2*L)) ≤ z.im^2 := by
    linarith
  linarith [(div_le_iff₀ (show 0 < penalty L B (H+1)/(2*L) by positivity)).mp ht]

theorem Cell.outer (h : Cell D f q b B W V ω K L) (ht : |t| ≤ H) (hr : 1 ≤ width f t)
    (hc : Close D f t (wall K L B H) slack) : Outer D f t := by
  intro z hx hy hu
  rcases le_total ‖z‖ (wall K L B H) with he|he
  · have hh := hc z he
    unfold slack at hh
    exact (norm_le_norm_sub_add _ (Complex.exp (z^2/4))).trans
      (by linarith [exponent_upper hx hy])
  have hd : |z.re| ≤ 1 := by linarith
  exact (h.far ht hr hd hu).trans (Real.exp_le_exp.mpr (tail_cost h.L_pos he hd))

end Reservoir

end Exciton
