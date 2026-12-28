module

public import Exciton.TreeRows
public import Exciton.TreeRoute

/-! Peeling nonzero subdivision coordinates by their maximal height proves the exact nullity. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Grove

open Fermi Cold Weak Magnet Virtual Spread
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {T K : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    {t U a b : ℝ}

namespace Tree
variable (S : Tree T K) {i j : T} {l : K} {p q : Option T} {v : Node T K → ℂ}


omit [DecidableEq K] in
theorem joint_zero (hv : S.Equations v) (i : T) : v (joint i) = 0 := by
  classical
  by_contra hn
  let F := univ.filter (fun j => v (joint j) ≠ 0)
  obtain ⟨j,hj,hmax⟩ := exists_max_image F (fun k => S.height (some k))
    ⟨i,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
  have he (k : T) : (if S.parent k = some j then v (joint k) else 0) = 0 := by
    split
    · next hk =>
      by_contra h
      have hl := hmax k (mem_filter.mpr ⟨mem_univ _,h⟩)
      rw [S.climbs,hk] at hl
      omega
    rfl
  have hh := hv.2.1 (some j)
  simp only [he,sum_const_zero,add_zero] at hh
  exact (mem_filter.mp hj).2 (by simpa using hh)

theorem minimal (ht : 0 < t) : Minimal (S.net t) (majority T K) := by
  apply minimal_of_support (S.alternating t)
  rintro ((p|l)|i) hi y
  · exact (hi (stem_mem p)).elim
  · exact (hi (leaf_mem l)).elim
  have he : hopping (S.net t) *ᵥ (zeroBand (S.net t)).col y = 0 := by
    funext x
    exact congrArg (fun M => M x y) (null_eq (hopping_adj (S.net t)))
  exact S.joint_zero ((S.tree_kernel ht).mp he) i

theorem branch_value (hv : S.Equations v) (l : K) :
    v (leaf l) = -(v (stem (some (S.pin l))) + v (stem (S.parent (S.pin l)))) := by
  have he := hv.1 (S.pin l)
  simp only [S.distinct.eq_iff,sum_ite_eq',mem_univ,ite_true] at he
  exact eq_neg_of_add_eq_zero_right he

omit [DecidableEq K] in
theorem along (hv : S.Equations v) (i : T) (hi : i ∉ Set.range S.pin) :
    v (stem (some i)) = -v (stem (S.parent i)) := by
  have he := hv.1 i
  have hn (l : K) : S.pin l ≠ i := fun h => hi ⟨l,h⟩
  simp [hn] at he
  exact eq_neg_of_add_eq_zero_left he

end Tree

end Grove

end Exciton
