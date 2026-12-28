module

public import Exciton.ScreenReal

/-! The two residual fugacities may move to the measurement cut by cyclicity. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed.Layout

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion
open scoped ComplexOrder ComplexConjugate MatrixOrder
variable {T ι Z R : Type} [Fintype T] [Fintype ι] [Fintype Z] [Fintype R]
    [DecidableEq T] [DecidableEq ι] [DecidableEq Z] {d : ℕ} {U γ b t β x ε C ρ : ℝ}
    {G : Links T ι} {g : Net Z R} {α : R → ι} {θ : R → ℝ} {δ ϕ : ι → ℝ}
    {V : ι → Mat (Fock Z)} {s r : Finset T} {F I J B : Finset ι}
    {M N : Mat (Fock Z)} {R₀ : ℝ}
variable (D : Layout T Z U)
open Defect Coupled Desk
open scoped Kronecker
variable {Y : Type} [Fintype Y] [DecidableEq Y]
    {e : Y ≃ D.Config} {H K : Mat D.Config} {A B : Mat (Fock Z)}
    {J L : Mat (Fock Z × Y)}

theorem add_population (Z : Type) [Fintype Z] [DecidableEq Z] (u v z w : ℂ) :
    exp (populationSource Z (u+z) (v+w)) =
      exp (populationSource Z u v) * exp (populationSource Z z w) := by
  rw [population_entries,population_entries,population_entries,Cold.exp_entries,
    Cold.exp_entries,Cold.exp_entries,diagonal_mul_diagonal]
  apply congrArg diagonal
  funext i
  simp only [← Complex.exp_add]
  congr 1
  ring

omit [DecidableEq T] in
theorem source_rotate (α : R → ι) (g : Net Z R) (θ : R → ℝ) (β t : ℝ)
    (M : Mat (Fock Z)) (u v z w : ℂ) :
    (M * exp (populationSource Z (u+z) (v+w)) *
      exp (D.thermal (bundle α g θ) β t)).trace =
      (exp (populationSource Z z w) * M * exp (populationSource Z u v) *
        exp (D.thermal (bundle α g θ) β t)).trace := by
  rw [add_population,← Matrix.mul_assoc M,Matrix.mul_assoc (M * _),
    (D.source_thermal α g θ β t z w).exp_left.exp_right.eq,
    ← Matrix.mul_assoc,Matrix.trace_mul_comm _ (exp (populationSource Z z w))]
  simp only [Matrix.mul_assoc]

end Embed.Layout

end Exciton
