module

public import Exciton.LayerMask

/-! Holomorphic dependence on one variable per spacetime site, plus full recovery at unit weight. -/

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

variable {f : ℝ → ℝ → ℝ} {μ : ℝ}

variable {z : T → ℂ} {r₀ : ℝ}

variable {l : ι → ℂ}

open Expansion

omit [Fintype T] in
theorem gates_diff (s : Finset T) {z : ℂ → T → ℂ}
    (h : ∀ a, Differentiable ℂ fun w => z w a) :
    Differentiable ℂ fun w => D.gates s (z w) := by
  induction s using Finset.induction_on with
  | empty => simp_rw [D.gates_empty]; exact differentiable_const _
  | @insert a s ha ih =>
    simp_rw [D.gates_insert ha]
    exact ((differentiable_const _).add ((h a).smul (differentiable_const _))).mul ih

theorem layer_diff (G : Links T ι) (α : R → ι) (g : Net Z R)
    (τ t : ℝ) (f : ℝ → ℝ → ℝ) {z : ℂ → T → ℂ}
    (h : ∀ a, Differentiable ℂ fun w => z w a) :
    Differentiable ℂ fun w => D.layer G α g τ t f (z w) := by
  simp_rw [layer,← Complex.coe_smul]
  apply Differentiable.fun_smul (differentiable_const _)
  apply Differentiable.fun_mul (D.gates_diff univ h)
  apply diff_exp.comp
  unfold taxed bare change feed
  simp_rw [← Complex.coe_smul]
  apply Differentiable.fun_smul (differentiable_const _)
  apply Differentiable.fun_sub _ (differentiable_const _)
  apply Differentiable.fun_add (differentiable_const _)
  apply Differentiable.fun_smul (differentiable_const _)
  exact Differentiable.fun_sum fun i _ => ((h _).mul (h _)).smul (differentiable_const _)

theorem layer_full (G : Links T ι) (α : R → ι) (g : Net Z R)
    (τ t : ℝ) (f : ℝ → ℝ → ℝ) :
    D.layer G α g τ t f (mask univ) =
      Real.exp (τ * D.floorAt α g t f) • exp ((-τ) • D.taxed (bundle α g 0) t f) := by
  have hh : change (feed G (mask univ)) α g = bundle α g 0 := by
    funext i
    simp [change,feed,mask]
  rw [layer,hh,D.gates_one,Matrix.one_mul]

end Layout

end Embed

end Exciton
