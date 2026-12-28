module

public import Exciton.TwinStack

/-! Compare two radial weights without requiring separation of the marked sites. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas
set_option backward.isDefEq.respectTransparency false

open Torus Glaze
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s h m n : ℕ} {A : ι → ℝ} {u v : Point N → ℝ}

variable {p q w : Wind N} {k : Slot ι} {S T : Finset (Point N)}
    {X Y Z : Wind N →ₗ[ℝ] Wind N} {l b : List (Wind N)}

variable {F : ℕ → Finset (Point N)} {α β γ : ℝ} {a : ι}

variable {I : Type} [Fintype I] {c : I → Point N} {π₀ : Point N → Point N}
    {Y₀ : Set (Point N)} {j₀ i₀ : I}

open Real
variable {c₀ : Point N} {f : Point N → ℝ} {G : ℕ → Finset (Point N)}

variable [DecidableEq I] {T₀ : Type} {V : I → T₀ → Wind N}
    {F₀ : I → ℕ → Finset (Point N)} {u₀ : I → Point N → ℝ}

variable {Z₁ Z₂ : Set (Point N × ℕ)} {t₀ : List (Wind N)}



variable {x₀ y₀ : Point N} {W : Finset (Point N)} {k₀ : ℕ}

omit [∀ i, NeZero (N i)] [DecidableEq ι] in
theorem bonus_both (F G : ℕ → Finset (Point N)) (n : ℕ) (z : Point N) :
    bonus F n z ≤ bonus (both F G) n z ∧ bonus G n z ≤ bonus (both F G) n z ∧
    bonus (both F G) n z ≤ bonus F n z+bonus G n z := by
  induction n with
  | zero => simp [bonus]
  | succ n ih =>
    simp only [bonus,both,mem_union]
    by_cases hf : z ∈ F n <;> by_cases hg : z ∈ G n <;>
      simp only [hf,hg,ite_true,ite_false,true_or,false_or] <;>
      exact ⟨by linarith only [ih.1],by linarith only [ih.2.1],by linarith only [ih.2.2]⟩

theorem Rings.ratio (h : Rings S x y F G)
    (hx : gap m ≤ distance x z ∨ gap m ≤ distance x o ∨ m = 0)
    (hy : gap m ≤ distance y z ∨ gap m ≤ distance y o ∨ m = 0) (n : ℕ) :
    twinWeight F G n z ≤ exp (20+rangeD m z o/8)*twinWeight F G n o := by
  have ht := twin_pos F G n o
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,twinWeight,focus_sq,focus_sq,one_pow]
  let t := exp (11+rangeD m z o/128)
  have hn : 0 ≤ t := (exp_pos _).le
  have he : 2*t ≤ exp (20+rangeD m z o/8)^2 := by
    have hh := (by simpa using two_pow_exp 1 : (2:ℝ) ≤ exp 1)
    apply (mul_le_mul_of_nonneg_right hh hn).trans
    unfold t
    rw [← exp_add,sq,← exp_add,exp_le_exp]
    linarith only [range_nn m z o]
  have h₁ := bonus_both F G n o
  have hp := bonus_nn (both F G) n o
  have ha : bonus F n z+1 ≤ t*(bonus F n o+1) := h.left.compare hx n
  have hb : bonus G n z+1 ≤ t*(bonus G n o+1) := h.right.compare hy n
  apply le_trans _ (mul_le_mul_of_nonneg_right he (by positivity))
  linarith only [ha,hb,(bonus_both F G n z).2.2,mul_le_mul_of_nonneg_left h₁.1 hn,
    mul_le_mul_of_nonneg_left h₁.2.1 hn]

end Exciton.Boreas
