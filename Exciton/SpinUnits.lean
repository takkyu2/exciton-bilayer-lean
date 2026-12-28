module

public import Exciton.SpinProduct

/-! Tensor-product matrix-unit identities in the full physical algebra. -/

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

omit [Fintype T] in
theorem units_mul (s : Finset T) (u v w : D.Config) :
    D.units s u v * D.units s v w = D.units s u w := by
  induction s using Finset.induction_on with
  | empty => simp [D.units_empty]
  | @insert a s ha ih =>
    rw [D.units_add ha,D.units_add ha,D.units_add ha,← Matrix.mul_assoc,
      Matrix.mul_assoc (D.unit _ _ _),← (D.apart_unit ha u v _ _).eq,← Matrix.mul_assoc,
      D.unit_times,ite_eq_left rfl,Matrix.mul_assoc,ih]

omit [Fintype T] in
theorem units_cancel (ha : a ∈ s) (u v w l : D.Config) (hne : v a ≠ w a) :
    D.units s u v * D.units s w l = 0 := by
  rw [D.units_at ha,D.units_at ha,← Matrix.mul_assoc,
    Matrix.mul_assoc (D.unit _ _ _),← (D.apart_unit (notMem_erase a s) u v _ _).eq,
    ← Matrix.mul_assoc,D.unit_times,ite_eq_right hne,Matrix.zero_mul,Matrix.zero_mul]

abbrev spinUnit (u v : D.Config) := D.units univ u v

theorem spin_mul (u v w l : D.Config) :
    D.spinUnit u v * D.spinUnit w l = if v = w then D.spinUnit u l else 0 := by
  split
  · next he => subst w; exact D.units_mul _ _ _ _
  next he =>
    obtain ⟨a,ha⟩ := Function.ne_iff.mp he
    exact D.units_cancel (mem_univ a) u v w l ha

theorem spin_off (u v : D.Config) (he : u ≠ v) : (D.spinUnit u v).trace = 0 := by
  have ht := Matrix.trace_mul_comm (D.spinUnit u u) (D.spinUnit u v)
  rwa [D.spin_mul,D.spin_mul,ite_eq_left rfl,ite_eq_right he.symm,Matrix.trace_zero] at ht

end Layout


end Embed

end Exciton
