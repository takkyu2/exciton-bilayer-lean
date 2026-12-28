module

public import Exciton.PortSum
public import Exciton.DeskSingle

/-! The spectator delta for a two-component operator holds on the full heterogeneous spin basis. -/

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

open Classical in
omit [Fintype Z] [DecidableEq Z] in
theorem pair_eval (ha : a ≠ c) (V : Mat (D.Spin a × D.Spin c)) (u v : D.Config) :
    D.paired a c V u v = if Desk.ExceptTwo a c u v then V (u a,u c) (v a,v c) else 0 := by
  classical
  have hin (i : D.Spin a × D.Spin c) (he : D.putTwo v a c i = u) : i=(u a,u c) := by
    rw [← he]
    simp [putTwo,put,ha.symm]
  have hok : D.putTwo v a c (u a,u c) = u ↔ Desk.ExceptTwo a c u v := by
    constructor
    · intro he j hj hk
      have hf := congrFun he j
      simpa [putTwo,put,hj,hk] using hf.symm
    intro hh
    funext j
    by_cases hj : j=a
    · subst j; simp [putTwo,put]
    by_cases hk : j=c
    · subst j; simp [putTwo,put,hj]
    simp [putTwo,put,hj,hk,hh j hj hk]
  rw [paired,Matrix.of_apply,sum_eq_single (u a,u c)]
  · exact if_congr hok rfl rfl
  · intro i _ hi
    exact ite_eq_right (hi ∘ hin i)
  simp

end Layout

end Embed

end Exciton
