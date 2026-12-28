module

public import Exciton.CutForms

/-! An exact factorization of the part with at least one endpoint off the local ground space. -/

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
open scoped MatrixOrder

def screen (P : Mat I) (s : ℝ) := (1-P) + s • P
def mixed (P A : Mat I) (s : ℝ) :=
  P*A*(1-P) + (1-P)*A*P + s • ((1-P)*A*(1-P))

namespace Cut

theorem screen_adj (h : Cut P) (s : ℝ) : (screen P s).IsHermitian := by
  rw [screen,IsHermitian,conjTranspose_add,h.flip.adj.eq,conjTranspose_smul,star_trivial,h.adj.eq]

theorem screen_square (h : Cut P) (s : ℝ) :
    screen P s * screen P s = (1-P) + s^2 • P := by
  simp only [screen,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    h.zero,h.zero',h.square,h.flip.square,smul_smul,smul_zero,zero_add,add_zero,sq]

theorem screen_mix (h : Cut P) (s : ℝ) (A : Mat I) :
    screen P s * mixed P A s * screen P s = s • (A-P*A*P) := by
  have hp : screen P s * P = s • P := by
    rw [screen,Matrix.add_mul,h.zero',Matrix.smul_mul,h.square,zero_add]
  have hp' : P * screen P s = s • P := by
    rw [screen,Matrix.mul_add,h.zero,Matrix.mul_smul,h.square,zero_add]
  have hq : screen P s * (1-P) = 1-P := by
    rw [screen,Matrix.add_mul,h.flip.square,Matrix.smul_mul,h.zero,smul_zero,add_zero]
  have hq' : (1-P) * screen P s = 1-P := by
    rw [screen,Matrix.mul_add,h.flip.square,Matrix.mul_smul,h.zero',smul_zero,add_zero]
  simp only [mixed,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_assoc,← Matrix.mul_assoc (screen P s) P,
    ← Matrix.mul_assoc (screen P s) (1-P),hp,hp',hq,hq']
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,smul_sub]
  abel

theorem mixed_norm (h : Cut P) (ht : |t| ≤ 1) (ha : ‖A‖ ≤ a) : ‖mixed P A t‖ ≤ 3*a := by
  have hx (Q R : Mat I) (hq : Cut Q) (hr : Cut R) : ‖Q*A*R‖ ≤ a := by
    exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) hr.norm_le).trans
      ((norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) hq.norm_le).trans ha)))
  rw [mixed]
  apply (norm_add_le ..).trans
  rw [norm_smul,Real.norm_eq_abs]
  have he := (norm_add_le ..).trans (add_le_add (hx _ _ h h.flip) (hx _ _ h.flip h))
  exact (add_le_add he ((mul_le_of_le_one_left (norm_nonneg _) ht).trans
    (hx _ _ h.flip h.flip))).trans_eq (by ring)

end Cut


end Circuit

end Exciton
