module

public import Exciton.Layout

/-! The linear energy cost counts the degree of each component exactly. -/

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

omit [Fintype T] [Fintype ι] [DecidableEq ι] in
theorem ends_sum (G : Links T ι) (i : ι) :
    ∑ a ∈ G.ends i, D.A a = D.pairH G i := by
  simp [Links.ends,G.proper,pairH]

omit [DecidableEq ι] in
theorem counted (G : Links T ι) :
    ∑ i, D.pairH G i = ∑ a, ((G.starAt a).card:ℝ) • D.A a := by
  simp_rw [← D.ends_sum G]
  have hh (i : ι) : ∑ a ∈ G.ends i, D.A a = ∑ a, if a ∈ G.ends i then D.A a else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [hh]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_filter,sum_const,Nat.cast_smul_eq_nsmul]
  rfl

omit [DecidableEq ι] in
theorem cost (hd : G.Degree d) : ∑ i, D.pairH G i ≤ (d:ℝ) • D.total := by
  rw [D.counted,total,Finset.smul_sum]
  exact sum_le_sum fun a _ => smul_le_smul_of_nonneg_right (Nat.cast_le.mpr (hd a))
    (D.base a).well.ge

omit [Fintype ι] [DecidableEq ι] in
theorem difference (G : Links T ι) (i : ι) :
    D.total - D.pairH G i = ∑ a ∈ univ \ G.ends i, D.A a := by
  rw [total,← D.ends_sum,sub_eq_iff_eq_add]
  exact (sum_sdiff (subset_univ (G.ends i))).symm

omit [DecidableEq T] in
theorem total_adj : D.total.IsHermitian := by
  rw [IsHermitian,total,conjTranspose_sum]
  exact sum_congr rfl fun a _ => (D.base a).well.adj.eq

omit [Fintype ι] [DecidableEq ι] in
theorem compatible (G : Links T ι) (i : ι) : Commute (D.pairH G i) D.total :=
  Commute.sum_right _ _ _ fun _ _ => (D.commuting _ _).add_left (D.commuting _ _)

omit [Fintype T] [Fintype ι] [DecidableEq ι] in
theorem each (G : Links T ι) (i j : ι) : Commute (D.pairH G i) (D.pairH G j) :=
  ((D.commuting _ _).add_left (D.commuting _ _)).add_right
    ((D.commuting _ _).add_left (D.commuting _ _))

end Layout


end Embed

end Exciton
