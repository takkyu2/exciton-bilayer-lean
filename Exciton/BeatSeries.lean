module

public import Exciton.BeatProduct

/-! Exact noncommutative subset expansion, with a separate scalar coefficient for every selection. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Clockwork

open Coupled Desk Filter Topology
variable {E A I : Type} [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A]
  [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {k n m : ℕ} {s t : ℝ} {l : List E} {L : List A}

def pick {R : Type} [One R] (S : Finset A) (M : A → R) (i : A) :=
  if i ∈ S then M i else 1

omit [Fintype A] in
theorem unroll {R : Type} [Semiring R] (M H : A → R) (hl : L.Nodup) :
    (L.map fun i => (1 + M i) * H i).prod =
    ∑ S ∈ L.toFinset.powerset, (L.map fun i => pick S M i * H i).prod := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have hs := (List.nodup_cons.mp hl)
    have hi : i ∉ L.toFinset := by simpa using hs.1
    rw [List.map_cons,List.prod_cons,ih hs.2,List.toFinset_cons,sum_powerset_insert hi,
      add_mul,one_mul,add_mul,Finset.mul_sum,Finset.mul_sum]
    apply congrArg₂ (· + ·)
    · refine sum_congr rfl ?_
      intro S hS
      have hj : i ∉ S := fun h => hi (mem_powerset.mp hS h)
      rw [List.map_cons,List.prod_cons,show pick S M i = 1 from ite_eq_right hj,one_mul]
    refine sum_congr rfl ?_
    intro S hS
    rw [List.map_cons,List.prod_cons,show pick (insert i S) M i = M i from
      ite_eq_left (mem_insert_self ..)]
    have ht : (L.map fun j => pick (insert i S) M j * H j) =
        (L.map fun j => pick S M j * H j) := by
      apply List.map_congr_left
      intro j hj
      have hji : j ≠ i := by rintro rfl; exact hs.1 hj
      simp [pick,hji]
    rw [ht]

theorem separate_scale (S : Finset A) (M H : A → Mat I) (c : A → ℂ) (hl : Whole L) :
    (L.map fun i => pick S (fun i => c i • M i) i * H i).prod =
    (∏ i ∈ S, c i) • (L.map fun i => pick S M i * H i).prod := by
  have he (l : List A) :
      (l.map fun i => pick S (fun i => c i • M i) i * H i).prod =
      (l.map (pick S c)).prod • (l.map fun i => pick S M i * H i).prod := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons,List.prod_cons,ih]
      by_cases hi : i ∈ S
      · simp only [pick,ite_eq_left hi,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
        rw [mul_comm _ (c i)]
      simp [pick,hi]
  rw [he,hl.prod]
  have hp : (∏ i, pick S c i) = ∏ i ∈ S, c i := by
    unfold pick
    rw [← prod_filter]
    simp
  rw [hp]

end Clockwork

end Exciton
