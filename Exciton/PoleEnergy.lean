module

public import Exciton.PoleSupport
public import Exciton.PoleMetric

/-! Coercivity of the Sylvester map on the projected contact space. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Fermi

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {X I J E : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype E] {g : Net X E} {L : Finset X}
    {x y z : X} {U t b γ a : ℝ} {A B C P : Mat I} {K M N : Mat (Finset X)} {H : Mat (Fock X)}

open Thermal
variable {m n k : ℕ} {D : Mat (Fock X)}

variable {Y R : Type} [Fintype Y] [DecidableEq Y] [Fintype R]
    {f : Net Y R} {O' : Finset Y} {C B' : Matrix X Y ℂ} {Q : Mat (Both X Y)}

variable {B₀ C₀ : Matrix X Y ℂ} {r s : ℝ}


def meanWeight (g : Net X E) (f : Net Y R) (x : X) (y : Y) :=
  (weightAt g x + weightAt f y)/2

theorem transport_entry (hc : restricted g f C = C) (x : X) (y : Y) :
    transport g f C x y = (meanWeight g f x y:ℂ) * C x y := by
  have hl : zeroBand g * C = C := by simpa only [hc] using restriction_left g f C
  have hr : C * zeroBand f = C := by simpa only [hc] using restriction_right g f C
  rw [transport,weights,weights,Matrix.mul_assoc,hl,conjTranspose_mul,
    (zero_cut f).adj.eq,← Matrix.mul_assoc C,hr,diagonal_conjTranspose,
    Matrix.smul_apply,Matrix.add_apply,diagonal_mul,mul_diagonal,Complex.real_smul,meanWeight]
  simp
  ring

theorem transport_pair (hc : restricted g f C = C) :
    hsPair (transport g f C) C = ∑ x, ∑ y, meanWeight g f x y * ‖C x y‖^2 := by
  simp only [hsPair,trace,diag_apply,Matrix.mul_apply,Complex.re_sum,transport_entry hc,
    mul_assoc,conjTranspose_apply,Complex.star_def,Complex.mul_conj,← Complex.ofReal_mul,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem transport_floor (hc : restricted g f C = C) (hx : MinWeight g a) (hy : MinWeight f a) :
    a * sizeSq C ≤ hsPair (transport g f C) C := by
  simp only [transport_pair hc,sizeSq_eq,Finset.mul_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases h : C x y = 0
  · simp [h]
  obtain ⟨h₁,h₂⟩ := active_weights hc x y h hx hy
  exact mul_le_mul_of_nonneg_right (by unfold meanWeight; linarith) (sq_nonneg _)

theorem transport_cap (hc : restricted g f C = C)
    (hx : ∀ x, weightAt g x ≤ b) (hy : ∀ y, weightAt f y ≤ b) :
    sizeSq (transport g f C) ≤ b * hsPair (transport g f C) C := by
  simp only [sizeSq_eq,transport_pair hc,Finset.mul_sum,transport_entry hc,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,mul_pow]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  rw [← mul_assoc,sq_abs]
  have he : 0 ≤ meanWeight g f x y :=
    div_nonneg (add_nonneg (weight_ge _ _) (weight_ge _ _)) (by norm_num)
  exact mul_le_mul_of_nonneg_right (by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by unfold meanWeight; linarith [hx x,hy y]) he) (sq_nonneg _)

end Fermi

end Exciton
