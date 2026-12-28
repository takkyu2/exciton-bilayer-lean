module

public import Exciton.LocalPopulation

/-! The spin configuration has the sum of the original occupations in each active species. -/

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

def filling (u : D.Config) := ∑ a, (u a).val

theorem spin_size (u v : D.Config) (b : Bool) :
    species (Magnet.mass Z) b * D.spinUnit u v = (D.filling u:ℂ) • D.spinUnit u v := by
  rw [← D.sizes,Matrix.sum_mul,filling,Nat.cast_sum,Finset.sum_smul]
  refine sum_congr rfl fun a ha => ?_
  rw [spinUnit,D.units_at ha,← Matrix.mul_assoc,D.size_unit,Matrix.smul_mul]

theorem spin_count (u v : D.Config) (x y : Fock Z) (hne : D.spinUnit u v x y ≠ 0) :
    counts x = (D.filling u,D.filling u) := by
  have he (b : Bool) : kind b x = D.filling u := by
    have hs := D.spin_size u v b
    rw [species_diag] at hs
    have ht := congrArg (fun M => M x y) hs
    rw [diagonal_mul,Matrix.smul_apply,smul_eq_mul] at ht
    exact_mod_cast mul_right_cancel₀ hne ht
  exact Prod.ext (he false) (he true)

theorem canonical_unit (m : ℕ) (u v : D.Config) :
    (slot m * (slot m)ᴴ : Mat (Fock Z)) * D.spinUnit u v =
      if D.filling u = m then D.spinUnit u v else 0 := by
  ext x y
  have ht := preserve_slot ((D.spinUnit u v).col y) m (fun i => D.spin_count u v i y)
  rw [Matrix.mulVec_mulVec] at ht
  split <;> rename_i h <;> simp only [h,ite_true,ite_false] at ht <;> exact congrFun ht x

omit [Fintype T] [DecidableEq T] in
theorem unit_low (a : T) (i j : D.Spin a) : D.A a * D.unit a i j = 0 := by
  have ht : D.P a * D.unit a i j = D.unit a i j := by
    rw [← D.unit_proj,Matrix.sum_mul]
    simp [D.unit_times]
  rw [← ht,← Matrix.mul_assoc,(D.base a).well.low,Matrix.zero_mul]

theorem total_low (u v : D.Config) : D.total * D.spinUnit u v = 0 := by
  rw [total,Matrix.sum_mul]
  refine sum_eq_zero fun a ha => ?_
  rw [spinUnit,D.units_at ha,← Matrix.mul_assoc,D.unit_low,Matrix.zero_mul]

end Layout


end Embed

end Exciton
