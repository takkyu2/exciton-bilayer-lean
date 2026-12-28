module

public import Exciton.EncloseFilters

/-! A penalty supported on the exterior that vanishes identically on the target sector. -/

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

open Defect Coupled
variable {m k : ℕ} {ν : ℝ}

def flatTax (m k : ℕ) (ν : ℝ) (s : Finset T) (x y : ℝ) :=
  min 0 (taxBoth m ν 0 x y + fieldCost k ν s)

def flatWall (s : Finset T) (m k : ℕ) (ν : ℝ) :=
  D.fieldOut s (flatTax m k ν s)

omit [Fintype T] [DecidableEq T] [Fintype Z] in
theorem tax_error (hk : ∀ a, Fintype.card (D.piece a).X ≤ k) (hv : 0 ≤ ν)
    (m : ℕ) (s : Finset T) (i : Fock Z) :
    |taxBoth m ν 0 i.1.card i.2.card -
      taxBoth m ν 0 (D.remaining s false i) (D.remaining s true i)| ≤ fieldCost k ν s := by
  have hu : BoundedShift (taxBoth m ν 0) ν := by simpa using taxBoth_shift m hv 0
  refine (hu ..).trans ((mul_le_mul_of_nonneg_left (add_le_add
    (D.remaining_bound hk s false i) (D.remaining_bound hk s true i)) hv).trans ?_)
  unfold fieldCost
  exact le_of_eq (by ring)

omit [Fintype T] [DecidableEq T] in
theorem flat_vanish (hk : ∀ a, Fintype.card (D.piece a).X ≤ k) (hv : 0 ≤ ν)
    (m : ℕ) (s : Finset T) :
    sectionAt Z m m * D.flatWall s m k ν = 0 := by
  ext i j
  rw [sectionAt,flatWall,fieldOut,Defect.levels,mul_diagonal]
  by_cases h : i = j
  · subst j
    rw [diagonal_apply_eq]
    split
    next hi =>
      obtain ⟨ha,hb⟩ := Prod.mk.inj hi
      have he := (abs_le.mp (D.tax_error hk hv m s i)).2
      rw [ha,hb,show taxBoth m ν 0 m m = 0 by simp [taxBoth]] at he
      simp [flatTax,min_eq_left (show 0 ≤ taxBoth m ν 0 (D.remaining s false i)
        (D.remaining s true i) + fieldCost k ν s by linarith)]
    simp
  simp [h]

omit [Fintype T] [DecidableEq T] [Fintype Z] in
theorem flat_upper (hk : ∀ a, Fintype.card (D.piece a).X ≤ k) (hv : 0 ≤ ν)
    (m : ℕ) (s : Finset T) :
    D.flatWall s m k ν ≤ Thermal.source Z (taxBoth m ν 0) +
      (2 * fieldCost k ν s) • (1:Mat (Fock Z)) := by
  rw [Matrix.le_iff,Thermal.source,flatWall,fieldOut,Defect.levels,Defect.levels,
    ← Complex.coe_smul,smul_one_eq_diagonal,diagonal_add,diagonal_sub]
  refine posSemidef_diagonal_iff.mpr fun i => ?_
  simp only [← Complex.ofReal_add,← Complex.ofReal_sub]
  norm_cast
  rw [sub_nonneg,flatTax]
  exact (min_le_right ..).trans (by linarith only [(abs_le.mp (D.tax_error hk hv m s i)).1])

end Embed.Layout

end Exciton
