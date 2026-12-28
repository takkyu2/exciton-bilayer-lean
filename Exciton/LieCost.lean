module

public import Exciton.LieSeen

/-! Factorial growth of the absolute operator norm sum rooted at one contact. -/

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

structure SparseTurns (R : E → Mat I) (N : E → Finset E) (Δ : ℕ) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  shape : ∀ e, Seen R (N e) (R e)
  degree : ∀ e, (N e).card ≤ Δ
  norm : ∀ e, ‖R e‖ ≤ a

theorem SparseTurns.chain_le (h : SparseTurns R N Δ a) (n k : ℕ) (ht : T.card ≤ k*Δ)
    (hs : Seen R T A) :
    (∑ u : Fin n → E, ‖chain R u A‖) ≤
      k.ascFactorial n * (2*a*(Δ:ℝ))^n * ‖A‖ := by
  have ha := h.nonneg
  induction n generalizing A T k with
  | zero =>
    rw [Fintype.sum_subsingleton _ Fin.elim0,chain]
    simp
  | succ n ih =>
    let c := ((k+1).ascFactorial n : ℝ) * (2*a*(Δ:ℝ))^n
    have hc : 0 ≤ c := by unfold c; positivity
    rw [hs.split]
    calc
      _ ≤ ∑ _e ∈ T, c*(2*a*‖A‖) := by
        refine sum_le_sum fun e _ => ?_
        have ht' : (N e ∪ T).card ≤ (k+1)*Δ := by
          have := h.degree e
          rw [Nat.add_mul,one_mul]
          exact (card_union_le ..).trans (by omega)
        apply (ih _ ht' (hs.grow (h.shape e))).trans
        apply mul_le_mul_of_nonneg_left _ hc
        exact (norm_bracket ..).trans (by gcongr; exact h.norm e)
      _ = (T.card:ℝ) * (c*(2*a*‖A‖)) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ((k*Δ:ℕ):ℝ) * (c*(2*a*‖A‖)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)
      _ = _ := by rw [choices,Nat.cast_mul,Nat.cast_mul,pow_succ]; unfold c; ring

theorem SparseTurns.anchor (h : SparseTurns R N Δ a) (hs : Seen R (N e) A) (n : ℕ) :
    (∑ u : Fin n → E, ‖chain R u A‖) ≤
      n.factorial * (2*a*(Δ:ℝ))^n * ‖A‖ := by
  simpa only [Nat.one_ascFactorial] using h.chain_le (T:=N e) n 1 (by simpa using h.degree e) hs


end Circuit

end Exciton
