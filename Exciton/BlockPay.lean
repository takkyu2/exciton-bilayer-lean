module

public import Exciton.GuardSum

/-! Cost of mixed second-order terms assigned to their two contacts. -/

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
open scoped MatrixOrder
variable {P₀ H₀ : E → Mat I} {γ : ℝ}

omit [DecidableEq E] [Fintype E] in
theorem Interaction.exchange_norm (h : Interaction A R V N Δ a b) (i j : E) :
    ‖exchange R V (first A R V) i j‖ ≤ 2*a*b := by
  have ha := h.nonneg
  have hh (D : Mat I) (hd : ‖D‖ ≤ b) : ‖bracket (R i) D‖ ≤ 2*a*b :=
    (norm_bracket ..).trans (by gcongr; exact h.norm i)
  rw [exchange,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have hx := (norm_add_le ..).trans (add_le_add (hh _ (h.v_norm j)) (hh _ (h.d_norm j)))
  linarith

def keepAt (P₀ : E → Mat I) (F : E → E → Mat I) (i j : E) :=
  P₀ i*P₀ j * F i j * (P₀ i*P₀ j)

def pay (P₀ : E → Mat I) (t a b : ℝ) (i j : E) :=
  (6*a*b*|t|) • ((1-P₀ i)+(1-P₀ j)) + (6*a*b*|t|^3) • (1:Mat I)

omit [DecidableEq E] [Fintype E] in
theorem Interaction.exchange_cost (h : Interaction A R V N Δ a b)
    (hp : ∀ i, Cut (P₀ i)) (hc : ∀ i j, Commute (P₀ i) (P₀ j)) (ht : |t| ≤ 1)
    (i j : E) :
    Guard (t^2 • (exchange R V (first A R V) i j -
      keepAt P₀ (exchange R V (first A R V)) i j)) (pay P₀ t a b i j) := by
  have ha := h.nonneg
  have hb := h.size
  have he := ((hp i).joint (hp j) (hc i j)).mixed_cost (h.exchange_norm i j) ht
  rw [show 3*(2*a*b) = 6*a*b by ring] at he
  exact he.expand (add_le_add (smul_le_smul_of_nonneg_left
    ((hp i).union_le (hp j) (hc i j)) (by positivity)) le_rfl)


end Circuit

end Exciton
