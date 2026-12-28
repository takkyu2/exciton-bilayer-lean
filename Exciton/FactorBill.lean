module

public import Exciton.ScaleChoice

/-! Explicit intensive error at arbitrary fixed positive exchange inverse temperature. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β : ℝ}
variable {π : Z → T} {G : Links T ι} {g : Net Z R} {a : T} {i j : ι}
    {α : R → ι} {r : R} {θ : R → ℝ} {S : Mat (Finset Z)} {W : Mat (Fock Z)}

namespace Layout
variable (D : Layout T Z U)
variable {c : T}
variable {s : Finset T}
variable {M N : Mat (Fock Z)} {H H' : Mat D.Config}
variable {δ ϕ : ι → ℝ}
open Defect
variable {m k : ℕ} {ν η : ℝ}
variable {w x : ℝ} {V : ι → Mat (Fock Z)}
variable {K : ℕ}
variable {L p n : ℕ} {y : ℝ}

def slope (p K : ℕ) (x b γ : ℝ) (d : ℕ) :=
  x*d*overhead (2*b/γ) b (2*d) + (4:ℝ)^K + 4*rate p K x b γ d

theorem defect_bill (hx : 0 < x) (he : β*t^2=x) (ht : |t| ≤ spinRadius p K x b γ d) (n : ℕ) :
    defectCost K (1/|t|) (β/2) γ ^ n ≤ Real.exp (n*((4:ℝ)^K*|t|)) := by
  rw [Real.exp_nat_mul]
  refine pow_le_pow_left₀ (defectCost_pos _ _ _ _).le ?_ _
  have hs := (Real.exp_le_exp.mpr (scale_choice hx he ht).2.1).trans (exchange_scale hx he).2.2
  unfold defectCost
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (pow_nonneg (by norm_num) K))).trans
    (by rw [add_comm]; exact Real.add_one_le_exp _)

theorem rate_bill (hx : 0 < x) (he : β*t^2=x) (p K : ℕ) (b γ : ℝ) (d : ℕ) (hn : 1 ≤ n) :
    1 + 4 * (Real.exp (-(1/|t|)) * rate p K x b γ d) ≤
      Real.exp (n*(4*rate p K x b γ d*|t|)) := by
  have hh := rate_ge p K x b γ d
  have hs := mul_le_mul_of_nonneg_right (exchange_scale hx he).2.2 hh
  rw [add_comm]
  refine le_trans (add_le_add ?_ le_rfl) (Real.add_one_le_exp _)
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hn))
  linarith

end Layout

end Embed

end Exciton
