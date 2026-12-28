module

public import Exciton.LocalShift
public import Exciton.FaultDensity

/-! Resolve the local count into the band weights and a bounded remainder on excited states. -/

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

omit [DecidableEq T] [Fintype T] in
theorem population_bounds (hK : Fintype.card (D.piece a).X ≤ K) :
    0 ≤ D.sizeAt a false ∧ D.sizeAt a false ≤ (K:ℝ) • (1:Mat (Fock Z)) := by
  rw [← D.inside_matrix]
  have hi (v : Fock Z) : 0 ≤ D.inside a v ∧ D.inside a v ≤ (K:ℝ) := by
    have ht := D.inside_bound a v
    rw [restCount,Pi.sub_apply,sub_sub_cancel] at ht
    exact ⟨sum_nonneg fun _ _ => by split <;> simp,
      (le_abs_self _).trans (ht.trans (Nat.cast_le.mpr hK))⟩
  constructor
  · rw [Matrix.nonneg_iff_posSemidef,levels,posSemidef_diagonal_iff]
    exact fun i => by exact_mod_cast (hi i).1
  rw [Matrix.le_iff,← Complex.coe_smul,smul_one_eq_diagonal,levels,diagonal_sub,
    posSemidef_diagonal_iff]
  exact fun i => sub_nonneg.mpr (by exact_mod_cast (hi i).2)

omit [DecidableEq T] [Fintype T] in
theorem unit_cut (a : T) (i : D.Spin a) : Cut (D.unit a i i) :=
  ⟨D.unit_star a i i,by rw [D.unit_times,ite_eq_left rfl]⟩

def highNumber (a : T) := (1-D.P a)*D.sizeAt a false*(1-D.P a)

omit [DecidableEq T] [Fintype T] in
theorem high_bounds (hK : Fintype.card (D.piece a).X ≤ K) :
    0 ≤ D.highNumber a ∧ D.highNumber a ≤ (K:ℝ) • (1-D.P a) := by
  obtain ⟨hl,hr⟩ := D.population_bounds hK
  have hp := (D.base a).well.cut.flip
  constructor
  · simpa only [Matrix.mul_zero,Matrix.zero_mul,highNumber] using compress_le hp hl
  simpa only [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hp.square,highNumber]
    using compress_le hp hr

omit [Fintype T] [DecidableEq T] in
theorem number_pieces (a : T) :
    D.sizeAt a false = (∑ i : D.Spin a, (i.val:ℝ) • D.unit a i i) + D.highNumber a := by
  have he : D.sizeAt a false * D.P a = ∑ i : D.Spin a, (i.val:ℝ) • D.unit a i i := by
    rw [← D.unit_proj,Matrix.mul_sum]
    exact sum_congr rfl fun i _ => by rw [D.size_unit,← Complex.coe_smul,Complex.ofReal_natCast]
  rw [← he,highNumber,Matrix.sub_mul,Matrix.one_mul,(D.proj_size a a false).eq,
    Matrix.sub_mul,Matrix.mul_assoc _ (D.P a),(D.base a).well.cut.zero,Matrix.mul_zero,
    sub_zero,← Matrix.mul_add,add_sub_cancel,Matrix.mul_one]

end Layout

end Embed

end Exciton
