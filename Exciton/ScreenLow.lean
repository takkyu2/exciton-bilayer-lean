module

public import Exciton.ExteriorGas

/-! Fixed charge after a general operator insertion. No conservation law for the insertion is assumed. -/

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
variable {m : ℕ} {f : Y → ℝ} {P : Mat Y}

theorem diagonal_transfer (e : Y ≃ D.Config) (c : ℝ)
    (he : ∀ y, f y = (D.filling (e y):ℝ)-c) (hn : D.MovesAs M H) (m : ℕ) :
    (M * D.low m).trace = fixedTrace f (m-c) (Desk.pull e H) := by
  rw [low,Matrix.mul_sum,trace_sum,selected,Finset.sum_filter,
    ← e.sum_comp (fun u => if D.filling u = m then (M * D.spinUnit u u).trace else 0),
    fixedTrace,Finset.sum_filter]
  simp only [he,sub_left_inj,Nat.cast_inj,pull_apply,hn.trace]

theorem blank_measure (hr : Routed D.label G g α) (hθ : D.Phases G g α θ δ ϕ)
    (e : Y ≃ D.Config) (c : ℝ) (he : ∀ y, f y = (D.filling (e y):ℝ)-c)
    (hn : D.MovesAs N H) (m : ℕ) (β t : ℝ) :
    D.coefficient G (bundle α g θ) β t m N ∅ ∅ =
      fixedTrace f (m-c) (Desk.pull e H *
        exp ((-(β*t^2)) • Desk.pull e (D.network G g α δ ϕ))) := by
  have hh := D.diagonal_transfer e c he
    (hn.times ((D.cluster_action hr hθ).heat (β*t^2))) m
  rw [map_mul,pull_exp,pull_real] at hh
  rw [D.no_marks hr,Matrix.trace_mul_comm _ N,← Matrix.mul_assoc]
  exact hh

theorem fixed_insert (hf : Conserves f P) (t : ℂ) (q : ℝ) (K : Mat Y) :
    fixedTrace f q (K * exp (P + Desk.field f t)) =
    Complex.exp (t*q) * fixedTrace f q (K * exp P) := by
  rw [Matrix.exp_add_of_commute _ _ (field_comm hf t).symm,Desk.field,Cold.exp_entries,
    ← Matrix.mul_assoc,fixedTrace,fixedTrace,Finset.mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mul_diagonal,(mem_filter.mp hj).2,mul_comm]

theorem fixed_price (f : Y → ℝ) (q : ℝ) (c : ℂ) (P K : Mat Y) :
    fixedTrace f q (K * exp (c • 1 + P)) = Complex.exp c * fixedTrace f q (K * exp P) := by
  rw [Matrix.exp_add_of_commute _ _ ((Commute.one_left P).smul_left _),
    Ribbon.exp_scalar,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,fixedTrace,fixedTrace,
    Finset.mul_sum]
  exact sum_congr rfl fun _ _ => rfl

end Embed.Layout

end Exciton
