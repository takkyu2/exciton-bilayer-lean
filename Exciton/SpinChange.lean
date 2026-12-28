module

public import Exciton.SpinUnits

/-! One- and two-component matrix units implement actual changes of the local particle counts. -/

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

def put (u : D.Config) (a : T) (i : D.Spin a) : D.Config := Function.update u a i

omit [Fintype T] in
theorem unaffected (ha : a ∉ s) (u v : D.Config) (i : D.Spin a) :
    D.units s (D.put u a i) v = D.units s u v := by
  induction s using Finset.induction_on with
  | empty => simp [D.units_empty]
  | @insert c s hc ih =>
    obtain ⟨he,hs⟩ := not_or.mp (mt mem_insert.mpr ha)
    rw [D.units_add hc,D.units_add hc,ih hs]
    simp [put,Ne.symm he]

theorem change_one (u v : D.Config) (a : T) (i j : D.Spin a) :
    D.unit a i j * D.spinUnit u v =
      if j = u a then D.spinUnit (D.put u a i) v else 0 := by
  unfold spinUnit
  rw [D.units_at (mem_univ a) u,D.units_at (mem_univ a) (D.put u a i),D.unaffected (notMem_erase _ _),
    ← Matrix.mul_assoc,D.unit_times]
  split <;> simp [put]

def putTwo (u : D.Config) (a c : T) (i : D.Spin a × D.Spin c) :=
  D.put (D.put u c i.2) a i.1

theorem change_two (u v : D.Config) (hac : a ≠ c) (i j : D.Spin a × D.Spin c) :
    D.unit a i.1 j.1 * D.unit c i.2 j.2 * D.spinUnit u v =
      if j = (u a,u c) then D.spinUnit (D.putTwo u a c i) v else 0 := by
  rw [Matrix.mul_assoc,D.change_one]
  by_cases he : j.2 = u c
  · rw [ite_eq_left he,D.change_one]
    simp [putTwo,put,hac,Prod.ext_iff,he]
  rw [ite_eq_right he,Matrix.mul_zero,ite_eq_right (show j ≠ (u a,u c) from
    fun ht => he (congrArg Prod.snd ht))]

theorem join_action (u v : D.Config) (hac : a ≠ c) (V : Mat (D.Spin a × D.Spin c)) :
    D.joinOp a c V * D.spinUnit u v =
      ∑ i, V i (u a,u c) • D.spinUnit (D.putTwo u a c i) v := by
  simp only [joinOp,Matrix.sum_mul,Matrix.smul_mul,D.change_two u v hac]
  simp [smul_ite]

end Layout


end Embed

end Exciton
