module

public import Exciton.Insertion
public import Exciton.Ward

/-! Separating one repulsion term, with constants depending on local commutators only. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Spread

open Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {K A B : Mat I} {P : J → Mat I} {U β r a b C : ℝ}

def scatter (K : Mat I) (P : J → Mat I) (U : ℝ) := generator K K P U
def state (K : Mat I) (P : J → Mat I) (U β : ℝ) := exp (β • scatter K P U)

omit [Fintype I] [DecidableEq I] in
theorem cross_adj (A B : Mat I) : (cross A B)ᴴ = cross Aᴴ Bᴴ := by
  rw [cross,conjTranspose_kronecker,← bar_adj,cross]

omit [Fintype I] in
theorem scatter_adj (hk : K.IsHermitian) (hp : ∀ i, (P i).IsHermitian) (U : ℝ) :
    (scatter K P U).IsHermitian := by
  simp only [IsHermitian,scatter,generator,conjTranspose_add,conjTranspose_smul,star_trivial,
    conjTranspose_sum,cross_adj,hk.eq,conjTranspose_one,fun i => (hp i).eq]

theorem commutator (K A B : Mat I) (P : J → Mat I) (U : ℝ) :
    bracket (scatter K P U) (cross A B) =
      cross (bracket K A) B + cross A (bracket K B) +
      U • ∑ i, (cross (P i * A) (P i * B) - cross (A * P i) (B * P i)) := by
  change scatter K P U * cross A B - cross A B * scatter K P U = _
  simp only [scatter,generator,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.sum_mul,Matrix.mul_sum,cross_mul,mul_one,one_mul,sum_sub_distrib,smul_sub]
  have e (X Y Z : Mat I) : cross (X-Y) Z = cross X Z - cross Y Z := by
    ext i j
    simp only [cross,kroneckerMap_apply,Matrix.sub_apply,_root_.sub_mul]
  have f (X Y Z : Mat I) : cross X (Y-Z) = cross X Y - cross X Z := by
    rw [cross,bar_sub,kron_sub_right]
    rfl
  change _ = cross (K*A-A*K) B + cross A (K*B-B*K) + _
  rw [e,f]
  abel

structure Regular (K : Mat I) (P : J → Mat I) (U β r C : ℝ) : Prop where
  adj : K.IsHermitian
  probe : ∀ i, (P i).IsHermitian
  norm : ∀ i, Bound (P i) 1
  commute : ∀ i j, P i * P j = P j * P i
  size : ∀ i, Bound (bracket K (P i)) C
  norm_pos : 0 ≤ C
  repulsion : 0 < U
  start : 0 < r
  cold : r ≤ β
  weight : 0 < (state K P U β).trace.re

variable [Nonempty I]

theorem scatter_channel (K : Mat I) (P : J → Mat I) (hu : 0 < U) :
    channel (scatter K P U) := fun _ h _ ht => h.evolve K P hu.le ht

theorem Regular.pos (h : Regular K P U β r C) : Positive (state K P U β) :=
  (scatter_channel _ _ h.repulsion).heat (h.start.le.trans h.cold)

omit [Nonempty I] in
theorem Regular.up (h : Regular K P U β r C) (ha : Bound A a) (ha' : 0 ≤ a) :
    score (state K P U β) A ≤ a^2 :=
  score_upper ((scatter_adj h.adj h.probe U).smul (by simp [IsSelfAdjoint])) h.weight ha ha'

omit [Nonempty I] in
theorem Regular.isolate (h : Regular K P U β r C) (i : J) :
    Bound ((scatter K P U - U • cross (P i) (P i)) * cross (P i) (P i) -
      cross (P i) (P i) * scatter K P U) (C + C + U) := by
  let H := scatter K P U
  let M := cross (P i) (P i)
  have he : bracket H M = cross (bracket K (P i)) (P i) + cross (P i) (bracket K (P i)) := by
    rw [show H = scatter K P U from rfl,show M = cross (P i) (P i) from rfl,commutator]
    simp only [fun j => h.commute j i,sub_self,sum_const_zero,smul_zero,add_zero]
  have ha : Bound M 1 := by simpa using (h.norm i).cross (h.norm i) zero_le_one
  have hb : Bound (bracket H M) (C+C) := by
    rw [he]
    simpa using ((h.size i).cross (h.norm i) h.norm_pos).add
      ((h.norm i).cross (h.size i) zero_le_one)
  rw [Matrix.sub_mul,sub_right_comm]
  exact hb.sub (by simpa [abs_of_pos h.repulsion] using (ha.real U).mul ha)

def charge (r U C a : ℝ) := 2 * factor r a (C+C+U) / U

omit [Nonempty I] in
theorem charge_pos (hr : 0 < r) (hu : 0 < U) (C a : ℝ) : 0 < charge r U C a :=
  div_pos (mul_pos (by norm_num) (factor_pos hr _ _)) hu

theorem Regular.right (h : Regular K P U β r C) (ha : Bound A a) (ha' : 0 ≤ a) (i : J) :
    score (state K P U β) (A * P i) ^ 2 ≤ charge r U C a * score (state K P U β) A := by
  classical
  let Q (j : J) := if j = i then 0 else P j
  have hq : ∀ j, (Q j).IsHermitian := by
    intro j
    unfold Q
    split
    · exact isHermitian_zero
    exact h.probe _
  have he : scatter K Q U = scatter K P U - U • cross (P i) (P i) := by
    have hz : (∑ j, cross (Q j) (Q j)) =
        (∑ j, cross (P j) (P j)) - cross (P i) (P i) := by
      rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ (fun j => cross (P j) (P j))
        (mem_univ i), add_sub_cancel_right]
      have hz' : cross (Q i) (Q i) = 0 := by ext; simp [cross,Q,kroneckerMap_apply]
      rw [hz',add_zero]
      exact sum_congr rfl fun j hj => by simp only [Q,ite_eq_right (mem_erase.mp hj).1]
    rw [scatter,scatter,generator,generator,hz,smul_sub,add_sub_assoc]
  exact insert_score (scatter_channel K Q h.repulsion) (scatter_channel K P h.repulsion) he
    (scatter_adj h.adj hq _) (scatter_adj h.adj h.probe _) h.weight h.start h.cold h.repulsion
    ha ha' (h.norm i) (he.symm ▸ h.isolate i)

theorem Regular.left (h : Regular K P U β r C) (ha : Bound A a) (ha' : 0 ≤ a) (i : J) :
    score (state K P U β) (P i * A) ^ 2 ≤ charge r U C a * score (state K P U β) A := by
  have he : (state K P U β).IsHermitian :=
    ((scatter_adj h.adj h.probe _).smul (by simp [IsSelfAdjoint])).exp
  have ht := h.right ha.adj ha' i
  rw [score_adj he A,← (h.probe i).eq,← conjTranspose_mul,score_adj he] at ht
  exact ht


end Spread

end Exciton
