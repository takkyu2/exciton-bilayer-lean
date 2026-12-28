module

public import Exciton.FlintPatch

/-! Factor a diagonal gauge into local gauge maps on a dependent tensor product. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton.Flint
set_option backward.isDefEq.respectTransparency false

open Embed Cold Weak Virtual Magnet Circuit Thermal Ribbon Expansion Layout Defect Desk
open scoped ComplexOrder ComplexConjugate Kronecker MatrixOrder
variable {X Y : Type}

open Partitioned Coupled Clockwork
variable {I E : Type} [Fintype I] [DecidableEq I] {X₀ : I → Type} [∀ i, DecidableEq (X₀ i)]
    {v : Word X₀ → ℝ} {w : ∀ i, X₀ i → ℝ} {A B : ∀ i, Mat (X₀ i)} {J : Finset I}
    {k : I → ℂ}

def Compatible (v : Word X₀ → ℝ) (w : ∀ i, X₀ i → ℝ) :=
  ∀ x y, v y - v x = ∑ i, (w i (y i)-w i (x i))

omit [Fintype I] [DecidableEq I] in
theorem phase_sum (f : I → ℝ) (J : Finset I) :
    Virtual.phase (∑ i ∈ J, f i) = ∏ i ∈ J, Virtual.phase (f i) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [prod_insert hi,sum_insert hi,← ih,compose]

omit [DecidableEq I] [∀ i, DecidableEq (X₀ i)] in
theorem Compatible.split (h : Compatible v w) (A : ∀ i, Mat (X₀ i)) :
    rotate v (tensor A) = tensor (fun i => rotate (w i) (A i)) := by
  ext x y
  simp only [entry,tensor_at,h x y,phase_sum,prod_mul_distrib]

theorem Compatible.slice (h : Compatible v w)
    (ha : ∀ i, rotate (w i) (A i) = B i) (J : Finset I) :
    rotate v (Partitioned.slice J A) = Partitioned.slice J B := by
  rw [Partitioned.slice,h.split,Partitioned.slice]
  congr 1
  funext i; split <;> simp [ha]

theorem Compatible.scale [∀ i, Fintype (X₀ i)] (h : Compatible v w) (ha : ∀ i, k i • rotate (w i) (A i) = A i)
    (J : Finset I) : (∏ i ∈ J, k i) • rotate v (Partitioned.slice J A) = Partitioned.slice J A := by
  rw [Partitioned.slice,h.split]
  ext x y
  have he : (∏ i ∈ J, k i) = ∏ i, if i ∈ J then k i else (1:ℂ) := by
    rw [← prod_filter,filter_mem_eq_inter,univ_inter]
  rw [Matrix.smul_apply,smul_eq_mul,tensor_at,tensor_at,he,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ J
  · simp only [ite_eq_left hi]
    exact congrArg (fun M => M (x i) (y i)) (ha i)
  simp [hi]

theorem Compatible.onsite (h : Compatible v w) (ha : ∀ i, rotate (w i) (A i) = A i)
    (J : Finset I) : rotate v (Partitioned.onsite J A) = Partitioned.onsite J A := by
  rw [Partitioned.onsite,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [insertAt,h.split]
  congr 1
  funext j
  by_cases he : j = i
  · subst j; simp [localize,ha]
  simp [localize,he]

end Exciton.Flint
