module

public import Exciton.LieCost

/-! Cancellation of the combinatorial factorial and the Lie series denominator. -/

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

def packet (R : E → Mat I) (B D : Mat I) (t : ℝ) {n : ℕ} (u : Fin n → E) :=
  monomial t (n+1) • chain R u ((n:ℝ) • B + D)

omit [DecidableEq E] in
theorem packet_sum (R : E → Mat I) (B D : Mat I) (t : ℝ) (n : ℕ) :
    (∑ u : Fin n → E, packet R B D t u) = piece (∑ e, R e) B D t n := by
  rw [piece,chain_sum,smul_sum]
  rfl

theorem packet_aux (n : ℕ) (b t a : ℝ) :
    |monomial t (n+1)| * ((n.factorial : ℝ) * a^n * ((n+1:ℝ)*b)) =
      b * |t| * (a*|t|)^n := by
  rw [monomial,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,abs_div,abs_pow,
    abs_of_pos (by positivity : 0 < ((n:ℝ)+1)*n.factorial),mul_pow,pow_succ]
  field_simp

theorem SparseTurns.packet_le (h : SparseTurns R N Δ a)
    (hs : Seen R (N e) B) (hd : Seen R (N e) D) (hb : ‖B‖ ≤ b) (hc : ‖D‖ ≤ b)
    (t : ℝ) (n : ℕ) :
    (∑ u : Fin n → E, ‖packet R B D t u‖) ≤ b * |t| * (2*a*Δ*|t|)^n := by
  have ha := h.nonneg
  simp only [packet,norm_smul,Real.norm_eq_abs,← Finset.mul_sum]
  rw [← packet_aux n b t (2*a*Δ)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (h.anchor (hs.stacked hd (n:ℝ)) n).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (norm_add_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)),add_mul,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) hc


end Circuit

end Exciton
