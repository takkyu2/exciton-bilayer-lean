module

public import Exciton.RealGauge
public import Exciton.LogSpin

/-! A charging bound controlled by the square of the inter-island hopping. -/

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

open Thermal
variable {u v τ : ℝ}
variable {C : ℝ}

variable {l l' : R → ℝ}

open SoftTwist
variable {u₀ : Z → ℝ}

omit [Fintype T] [Fintype Z] [Fintype R] [DecidableEq T] [DecidableEq Z] in
theorem boost_assemble (hu : ∀ e, grad D.dense u₀ e = 0) (g : Net Z R) (t : ℝ) :
    boost (D.assemble g t) u₀ = D.assemble (boost g u₀) t := by
  suffices h : (boost (D.assemble g t) u₀).amp = (D.assemble (boost g u₀) t).amp by
    unfold boost dial assemble at h ⊢
    congr 1
  funext e
  cases e with
  | inl i =>
    change Real.cosh (grad D.dense u₀ i) * D.dense.amp i = _
    rw [hu i,Real.cosh_zero,one_mul]
    rfl
  | inr i =>
    change Real.cosh (grad g u₀ i) * (t*g.amp i) = t * (Real.cosh (grad g u₀ i) * g.amp i)
    rw [mul_left_comm]

namespace Budget
variable {D}
variable (q : D.Budget G α g m p K d γ b β t)
include q

theorem dirichlet [Nonempty T] (hu : ∀ e, grad D.dense u₀ e = 0)
    (hx : ∀ r, |grad g u₀ r| ≤ 1) (x y : Z) :
    ‖Exciton.G (D.assemble g t) m U β 0 x y‖ ≤
      Real.exp (ceiling p K d γ b * (1+β*t^2) * (∑ r, grad g u₀ r ^ 2) - 2*(u₀ y - u₀ x)) := by
  let l := fun r => Real.cosh (grad g u₀ r)
  have he (r) : |l r - 1| ≤ grad g u₀ r ^ 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh _))]
    exact cosh_loss (hx r)
  have hl (r) : |l r| ≤ 2 := by
    rw [abs_of_pos (Real.cosh_pos _)]
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (hx r) 2
    rw [sq_abs,one_pow] at h₁
    linarith [(le_abs_self _).trans (he r)]
  have hm := D.margin_fits q.inside
  refine (gauge_ratio (D.proper q.route.proper t) hm U β u₀ x y).trans ?_
  rw [D.boost_assemble hu,div_le_iff₀ (Z_pos _ hm ..)]
  have hC := ceiling_pos p K d γ b
  have hβ := q.temp
  refine (mul_le_mul_of_nonneg_left (q.cost_right hl) (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (Z_pos _ hm ..).le
  apply Real.exp_le_exp.mpr
  have hsum := mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) fun r _ => he r)
    (show 0 ≤ ceiling p K d γ b * (1+β*t^2) by positivity)
  linarith only [hsum]

end Budget
end Layout

end Embed

end Exciton
