module

public import Exciton.ReadyCounts

/-! Group the all-ground contribution by the exact total number. -/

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

omit [DecidableEq T] [DecidableEq Z] [Fintype Z] in
theorem filling_le (u : D.Config) : D.filling u ≤ D.last :=
  sum_le_sum fun a _ => (mem_Icc.mp (u a).property).2

omit [Fintype Z] [DecidableEq Z] in
theorem weighted_sum (m : ℕ) (H : Mat D.Config) (x ν : ℝ) :
    D.weighted m H x ν =
      ∑ k ∈ Finset.range (m+1+D.last), Real.exp (-(ν*|(k:ℝ)-m|)) * D.spinZ k H x := by
  simp only [weighted,spinZ,selected,Complex.re_sum,sum_filter,Finset.mul_sum,apply_ite Complex.re,Complex.zero_re,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  have hh : D.filling u ∈ Finset.range (m+1+D.last) := mem_range.mpr (by
    have := D.filling_le u
    omega)
  simp [hh]

end Layout

end Embed

end Exciton
