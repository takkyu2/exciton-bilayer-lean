module

public import Exciton.CarryHeat

/-! An ordered subterm relation compatible with products without commutativity. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Kraus

open Spread Filter Topology
open scoped ComplexConjugate Kronecker ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I]
    {R S T A B : Mat (I × I)} {a b : ℝ} {z : ℂ}

def Part (S T : Mat (I × I)) := Carrier S ∧ Carrier (T - S)

omit [DecidableEq I] in
theorem Part.whole (h : Part S T) : Carrier T := by
  simpa only [sub_add_cancel] using h.2.add h.1

omit [DecidableEq I] in
theorem Part.trans (h : Part S T) (k : Part T R) : Part S R := by
  refine ⟨h.1,?_⟩
  simpa using k.2.add h.2

omit [DecidableEq I] in
theorem Part.mul (h : Part A S) (k : Part B T) : Part (A*B) (S*T) := by
  refine ⟨h.1.mul k.1,?_⟩
  rw [← sub_add_sub_cancel (S*T) (A*T) (A*B), ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact (h.2.mul k.whole).add (h.1.mul k.2)

omit [DecidableEq I] in
theorem Part.scale (h : Part A B) (ha : 0 ≤ a) : Part (a • A) (a • B) := by
  exact ⟨h.1.scale ha,by rw [← smul_sub]; exact h.2.scale ha⟩

theorem Part.tr (h : Part S T) : S.trace.re ≤ T.trace.re := by
  have he := h.2.tr
  rwa [trace_sub,Complex.sub_re,sub_nonneg] at he

omit [DecidableEq I] in
theorem self (h : Carrier S) : Part S S := ⟨h,by rw [sub_self]; exact empty⟩

omit [DecidableEq I] in
theorem chosen {J : Type*} {s : Finset J} {f : J → Mat (I × I)}
    (h : ∀ j ∈ s, Carrier (f j)) {i} (hi : i ∈ s) :
    Part (f i) (∑ j ∈ s, f j) := by
  classical
  refine ⟨h _ hi,?_⟩
  rw [← sum_erase_eq_sub hi]
  exact all fun j hj => h _ (mem_erase.mp hj).2

omit [DecidableEq I] in
theorem subset {J : Type*} {s t : Finset J} {f : J → Mat (I × I)}
    (h : ∀ j ∈ t, Carrier (f j)) (hsub : s ⊆ t) :
    Part (∑ j ∈ s, f j) (∑ j ∈ t, f j) := by
  classical
  refine ⟨all fun j hj => h _ (hsub hj),?_⟩
  rw [← sum_sdiff_eq_sub hsub]
  exact all fun j hj => h _ (mem_sdiff.mp hj).1

theorem deeper [Nonempty I] (h : Spread.channel R) (k : Part T S) (g : Carrier A) :
    (exp (R+T) * A).trace.re ≤ (exp (R+S) * A).trace.re :=
  compare (plus h k.whole) (plus h k.1)
    (by rw [add_sub_add_left_eq_sub]; exact k.2) g

end Kraus

end Exciton
