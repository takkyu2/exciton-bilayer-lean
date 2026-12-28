module

public import Exciton.Pressure
public import Exciton.Positivity

/-! Row and column sums for fermionic insertions and sparse perturbations. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

variable {I K X : Type} [Fintype I] [Fintype K] [Fintype X] [DecidableEq X]
variable {A B : Mat I} {a b : ℝ}

theorem Bound.mono (h : Bound A a) (hab : a ≤ b) : Bound A b :=
  ⟨fun i => (h.1 i).trans hab,fun i => (h.2 i).trans hab⟩

theorem Bound.one [DecidableEq I] : Bound (1 : Mat I) 1 := by
  constructor <;> intro i <;> simp [Matrix.one_apply,apply_ite norm]

theorem Bound.zero : Bound (0 : Mat I) 0 := by simp [Bound]

theorem Bound.add (h : Bound A a) (k : Bound B b) : Bound (A+B) (a+b) := by
  constructor
  · intro i
    exact (sum_le_sum fun j _ => norm_add_le (A i j) (B i j)).trans
      (by rw [sum_add_distrib]; exact add_le_add (h.1 i) (k.1 i))
  · intro j
    exact (sum_le_sum fun i _ => norm_add_le (A i j) (B i j)).trans
      (by rw [sum_add_distrib]; exact add_le_add (h.2 j) (k.2 j))

theorem Bound.neg (h : Bound A a) : Bound (-A) a := by simpa [Bound] using h

theorem Bound.adj (h : Bound A a) : Bound Aᴴ a := by
  simpa [Bound] using And.intro h.2 h.1

theorem Bound.smul (h : Bound A a) (c : ℂ) : Bound (c • A) (‖c‖*a) := by
  constructor
  · intro i
    simp only [Matrix.smul_apply,smul_eq_mul,norm_mul,← mul_sum]
    exact mul_le_mul_of_nonneg_left (h.1 i) (norm_nonneg _)
  · intro i
    simp only [Matrix.smul_apply,smul_eq_mul,norm_mul,← mul_sum]
    exact mul_le_mul_of_nonneg_left (h.2 i) (norm_nonneg _)

theorem Bound.real (h : Bound A a) (c : ℝ) : Bound (c • A) (|c| * a) := by
  simpa only [Complex.norm_real,Real.norm_eq_abs,Complex.coe_smul] using h.smul (c:ℂ)

theorem Bound.sum {ι : Type} (s : Finset ι) {f : ι → Mat I} {r : ι → ℝ}
    (h : ∀ i ∈ s, Bound (f i) (r i)) : Bound (∑ i ∈ s, f i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Bound.zero
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Bound.kron {B : Mat K} (h : Bound A a) (k : Bound B b)
    (ha : 0 ≤ a) : Bound (A ⊗ₖ B) (a*b) := by
  constructor
  · rintro ⟨i,k'⟩
    simp only [Fintype.sum_prod_type,kroneckerMap_apply,norm_mul,← Finset.mul_sum,← Finset.sum_mul]
    exact mul_le_mul (h.1 i) (k.1 k') (sum_nonneg fun _ _ => norm_nonneg _) ha
  · rintro ⟨i,k'⟩
    simp only [Fintype.sum_prod_type,kroneckerMap_apply,norm_mul,← Finset.mul_sum,← Finset.sum_mul]
    exact mul_le_mul (h.2 i) (k.2 k') (sum_nonneg fun _ _ => norm_nonneg _) ha

theorem Bound.left [DecidableEq K] (h : Bound A 1) :
    Bound (A ⊗ₖ (1 : Mat K)) 1 := by simpa only [mul_one] using h.kron (Bound.one (I:=K)) zero_le_one

theorem Bound.right [DecidableEq K] (h : Bound A 1) :
    Bound ((1 : Mat K) ⊗ₖ A) 1 := by simpa only [one_mul] using (Bound.one (I:=K)).kron h zero_le_one

theorem O_row (m : ℕ) (x y : X) (i : Fixed X m) : ∑ j, ‖O m x y i j‖ ≤ 1 := by
  by_cases he : ∃ j, O m x y i j ≠ 0
  · obtain ⟨j,hj⟩ := he
    rw [sum_eq_single j]
    · simp only [O,submatrix_apply,singleHop_apply]
      split <;> simp
    · intro k _ hk
      have hz : O m x y i k = 0 := by
        by_contra h
        exact hk (Subtype.ext ((singleHop_support h).2.2.trans (singleHop_support hj).2.2.symm))
      rw [hz,norm_zero]
    · simp
  · push Not at he
    simp [he]

theorem O_bound (m : ℕ) (x y : X) : Bound (O m x y) 1 := by
  refine ⟨O_row m x y, fun i => ?_⟩
  simpa only [← O_adj m x y,conjTranspose_apply,norm_star] using O_row m y x i

theorem excitation_bound (m : ℕ) (x y : X) :
    Bound (block m (exciton x * (exciton y)ᴴ)) 1 := by
  rw [block_exciton]
  simpa using (O_bound m x y).kron (O_bound m x y) zero_le_one

theorem G_le_one {E : Type} [Fintype E] (g : Net X E) {m : ℕ} (hm : m ≤ Fintype.card X)
    (U β : ℝ) (A : E → ℝ) (x y : X) : ‖G g m U β A x y‖ ≤ 1 := by
  rw [G,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Z_pos g hm ..),
    div_le_iff₀ (Z_pos g hm ..)]
  exact symmetric_insertion (excitation_bound m x y) (H_scale ..)

end Exciton
