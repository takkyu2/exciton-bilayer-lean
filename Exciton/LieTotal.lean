module

public import Exciton.LiePackets

/-! Assemble absolute estimates and the exact series before truncation. -/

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

structure Interaction (A : Mat I) (R V : E → Mat I) (N : E → Finset E) (Δ : ℕ)
    (a b : ℝ) : Prop extends SparseTurns R N Δ a where
  size : 0 ≤ b
  hop : ∀ e, Seen R (N e) (V e)
  vanish : ∀ e, Seen R (N e) (first A R V e)
  v_norm : ∀ e, ‖V e‖ ≤ b
  d_norm : ∀ e, ‖first A R V e‖ ≤ b

def layer (A : Mat I) (R V : E → Mat I) (t : ℝ) (n : ℕ) :=
  ∑ e, ∑ u : Fin n → E, packet R (V e) (first A R V e) t u

omit [DecidableEq E] in
theorem layers (A : Mat I) (R V : E → Mat I) (t : ℝ) :
    HasSum (layer A R V t) (actBy (t • ∑ i, R i) (A + t • ∑ e, V e) - A) := by
  refine (piece_sum _ _ _ _).congr_fun ?_
  intro n
  simp only [layer,packet_sum]

theorem Interaction.cost (h : Interaction A R V N Δ a b) (t : ℝ) (n : ℕ) :
    ‖layer A R V t n‖ ≤ Fintype.card E * (b * |t|) * (2*a*Δ*|t|)^n := by
  unfold layer
  apply (norm_sum_le ..).trans
  rw [mul_assoc (Fintype.card E : ℝ),← nsmul_eq_mul,← card_univ,← sum_const]
  exact sum_le_sum fun e _ => (norm_sum_le ..).trans (h.packet_le (h.hop e) (h.vanish e)
    (h.v_norm e) (h.d_norm e) t n)


end Circuit

end Exciton
