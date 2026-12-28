module

public import Exciton.Duality

/-! Joint positivity of canonical heat kernels and a finite-flux inequality. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

open NormedSpace
open scoped ComplexOrder
variable {X E I J : Type} [Fintype X] [DecidableEq X] [Fintype E]
variable {g : Net X E} {m : ℕ} {U β : ℝ}

theorem exp_positive [Fintype I] [DecidableEq I] {A : Mat I} (h : A.IsHermitian) :
    (exp A).PosDef := by
  let B := (1 / 2 : ℝ) • A
  have hb : B.IsHermitian := h.smul (by simp [IsSelfAdjoint])
  have he : B + B = A := by
    unfold B
    rw [← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by ring, one_smul]
  have hp := PosDef.conjTranspose_mul_self (exp B)
    (Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_exp B))
  rwa [hb.exp.eq, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), he] at hp

theorem Z_pos (g : Net X E) (hm : m ≤ Fintype.card X) (U β : ℝ) (A B : E → ℝ) :
    0 < Z g m U β A B := by
  let _ := fixed_nonempty hm
  exact (Complex.pos_iff.mp (exp_positive (H_scale g m U β A B)).trace_pos).1

theorem heat_trace (g : Net X E) (m : ℕ) (U β : ℝ) (A B : E → ℝ) :
    (heat g m U β A B).trace = Z g m U β A B := by
  have h := congrArg Matrix.trace (heat_hermitian g m U β A B).eq
  rw [trace_conjTranspose,Complex.star_def] at h
  exact (Complex.conj_eq_iff_re.mp h).symm

theorem bar_cross (A B : Mat I) : bar (cross A B) = cross (bar A) (bar B) := by
  ext; simp [cross,kroneckerMap_apply]

theorem bar_exp [Fintype I] [DecidableEq I] (A : Mat I) : bar (exp A) = exp (bar A) := by
  have h (M : Mat I) : bar M = (Mᴴ)ᵀ := rfl
  rw [h,h,Matrix.exp_transpose,Matrix.exp_conjTranspose]

theorem flux_reversal (hg : Proper g) (m : ℕ) (U β : ℝ) (A B : E → ℝ) :
    bar (heat g m U β A B) = heat g m U β (-A) (-B) := by
  rw [heat_pair hg,heat_pair hg,bar_exp]
  simp only [generator,bar_add,bar_cross,bar_smul,bar_sum,bar_O,bar_one,bar_drift]

theorem Z_even (hg : Proper g) (m : ℕ) (U β : ℝ) (A B : E → ℝ) :
    Z g m U β (-A) (-B) = Z g m U β A B := by
  rw [Z,Z,← flux_reversal hg,bar_trace,Complex.conj_re]

theorem heat_gram [Fintype J] (hg : Proper g) (hm : m ≤ Fintype.card X)
    (hu : 0 ≤ U) (hb : 0 ≤ β) (A : J → E → ℝ) :
    Gram (fun i j => heat g m U β (A i) (A j)) := by
  let _ := fixed_nonempty hm
  simp only [heat_pair hg]
  exact gram_exp (fun i => β • drift g m U (A i)) (fun x => O m x x) (mul_nonneg hb hu)

theorem diagonal_nonneg (hg : Proper g) (hm : m ≤ Fintype.card X)
    (hu : 0 ≤ U) (hb : 0 ≤ β) (A : E → ℝ) (D : Mat (Fixed X m)) :
    0 ≤ (heat g m U β A A * cross D D).trace := by
  simpa using heat_gram hg hm hu hb (fun _ : Unit => A) (fun _ => D)

theorem G_nonneg (hg : Proper g) (hm : m ≤ Fintype.card X)
    (hu : 0 ≤ U) (hb : 0 ≤ β) (A : E → ℝ) (x y : X) :
    0 ≤ G g m U β A x y := by
  rw [G,block_exciton]
  have hp : (0 : ℂ) ≤ Z g m U β A A := ⟨(Z_pos g hm U β A A).le,rfl⟩
  refine div_nonneg ?_ hp
  simpa only [cross,bar_O] using diagonal_nonneg hg hm hu hb A (O m x y)

theorem G_real (hg : Proper g) (hm : m ≤ Fintype.card X)
    (hu : 0 ≤ U) (hb : 0 ≤ β) (A : E → ℝ) (x y : X) :
    (G g m U β A x y).im = 0 ∧ 0 ≤ (G g m U β A x y).re := by
  have h := G_nonneg hg hm hu hb A x y
  exact ⟨h.2.symm,h.1⟩

theorem neg_kronecker (M N : Mat I) : (-M) ⊗ₖ N = -(M ⊗ₖ N) := by
  ext i j
  exact neg_mul _ _

theorem kronecker_neg (M N : Mat I) : M ⊗ₖ (-N) = -(M ⊗ₖ N) := by
  ext i j
  exact mul_neg _ _

theorem Z_midpoint (hg : Proper g) (hm : m ≤ Fintype.card X)
    (hu : 0 ≤ U) (hb : 0 ≤ β) (A B : E → ℝ) :
    Z g m U β A B + Z g m U β B A ≤ Z g m U β A A + Z g m U β B B := by
  let D (i : Bool) : Mat (Fixed X m) := if i then -1 else 1
  have h := (heat_gram hg hm hu hb (fun i : Bool => if i then B else A) D).1
  simp only [Fintype.sum_bool,D,ite_true,Bool.false_eq_true,ite_false,cross,bar_neg,
    bar_one,neg_kronecker,kronecker_neg,one_kronecker_one,neg_neg,mul_neg,mul_one,
    trace_neg,Complex.add_re,Complex.neg_re,Complex.zero_re] at h
  unfold Z
  linarith

theorem flux_dominance (hg : Proper g) (hm : m ≤ Fintype.card X)
    (hu : 0 ≤ U) (hb : 0 ≤ β) (A : E → ℝ) :
    Z g m U β A (-A) ≤ Z g m U β A A := by
  have h := Z_midpoint hg hm hu hb A (-A)
  have he := Z_even hg m U β A (-A)
  rw [neg_neg] at he
  rw [Z_even hg,he] at h
  linarith

theorem free_dominance (hg : Proper g) (hm : m ≤ Fintype.card X)
    (hu : 0 ≤ U) (hb : 0 < β) (A : E → ℝ) :
    free g m U β A A ≤ free g m U β A (-A) :=
  div_le_div_of_nonneg_right (neg_le_neg
    (Real.log_le_log (Z_pos g hm U β A (-A)) (flux_dominance hg hm hu hb.le A))) hb.le

end Exciton
