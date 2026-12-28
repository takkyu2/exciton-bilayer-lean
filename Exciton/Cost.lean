module

public import Exciton.Timeline

/-! A bound by imaginary time words, in dual form. A field has cost two and a propagator has cost one. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

variable {I : Type} [Fintype I] [DecidableEq I]
    {K A B : Op I} {n : ℕ} {s t a b : ℝ}

def Cost (K : Op I) (s : ℝ) (A : Op I) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∀ (f : Op I →ₗ[ℂ] ℂ) (C : ℝ), 0 ≤ C →
    (∀ n X, Word K n s X → ‖f X‖ ≤ C * 2 ^ n) → ‖f A‖ ≤ C * a

theorem Run.cost (h : Word K n s A) : Cost K s A (2^n) :=
  ⟨by positivity, fun _ _ _ hf => hf n A h⟩

theorem Cost.one : Cost K 0 1 1 := by simpa using (Run.unit (K := K) (P := fun _ _ => True)).cost

theorem Cost.zero : Cost K s 0 0 :=
  ⟨le_rfl, fun f c _ _ => by simp⟩

theorem Cost.bit (x : I) (p : Bool) : Cost K 0 (Exciton.bit x p) 2 := by
  simpa using (letter (K := K) x p).cost

theorem Cost.mono (h : Cost K s A a) (ha : a ≤ b) : Cost K s A b :=
  ⟨h.1.trans ha, fun f C hc hf => (h.2 f C hc hf).trans (mul_le_mul_of_nonneg_left ha hc)⟩

theorem Cost.add (h : Cost K s A a) (k : Cost K s B b) : Cost K s (A+B) (a+b) := by
  refine ⟨add_nonneg h.1 k.1,fun f C hc hf => ?_⟩
  rw [map_add,mul_add]
  exact (norm_add_le _ _).trans (add_le_add (h.2 _ _ hc hf) (k.2 _ _ hc hf))

theorem Cost.sub (h : Cost K s A a) (k : Cost K s B b) : Cost K s (A-B) (a+b) := by
  refine ⟨add_nonneg h.1 k.1,fun f C hc hf => ?_⟩
  rw [map_sub,mul_add]
  exact (norm_sub_le _ _).trans (add_le_add (h.2 _ _ hc hf) (k.2 _ _ hc hf))

theorem Cost.neg (h : Cost K s A a) : Cost K s (-A) a := by
  refine ⟨h.1,fun f C hc hf => ?_⟩
  rw [map_neg,norm_neg]
  exact h.2 _ _ hc hf

theorem Cost.smul (h : Cost K s A a) (z : ℂ) : Cost K s (z • A) (‖z‖ * a) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.1,fun f C hc hf => ?_⟩
  rw [map_smul,smul_eq_mul,norm_mul,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h.2 _ _ hc hf) (norm_nonneg _)

theorem Cost.mul (h : Cost K s A a) (k : Cost K t B b) : Cost K (s+t) (A*B) (a*b) := by
  refine ⟨mul_nonneg h.1 k.1,fun f C hc hf => ?_⟩
  have hl (m : ℕ) (X : Op I) (hx : Word K m t X) :
      ‖f (A * X)‖ ≤ C*a * 2^m := by
    rw [mul_right_comm]
    apply h.2 (f.comp (LinearMap.mulRight ℂ X)) (C*2^m) (by positivity)
    intro n Y hy
    have he := hf _ _ (hy.mul hx)
    rw [pow_add,← mul_assoc,mul_right_comm] at he
    exact he
  rw [← mul_assoc]
  exact k.2 (f.comp (LinearMap.mulLeft ℂ A)) (C*a) (mul_nonneg hc h.1) hl

theorem Cost.prod (h : Cost K 0 A a) (k : Cost K 0 B b) : Cost K 0 (A*B) (a*b) := by
  simpa only [add_zero] using h.mul k

theorem Cost.sum {J : Type} (S : Finset J) {F : J → Op I} {g : J → ℝ}
    (h : ∀ j ∈ S, Cost K s (F j) (g j)) : Cost K s (∑ j ∈ S, F j) (∑ j ∈ S, g j) := by
  refine ⟨sum_nonneg (fun j hj => (h j hj).1),fun f C hc hf => ?_⟩
  rw [map_sum,mul_sum]
  exact (norm_sum_le ..).trans (sum_le_sum fun j hj => (h j hj).2 _ _ hc hf)

theorem Cost.delay (K : Op I) (h : 0 ≤ t) : Cost K t (exp (t • K)) 1 := by
  simpa using (Run.delay (K := K) (P := fun _ _ => True) _ h).cost

def Envelope (K : Op I) (β M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ n A, Word K n β A → ‖A.trace‖ ≤ M * 2^n

theorem Cost.trace {β M : ℝ} (h : Cost K β A a) (hm : Envelope K β M) :
    ‖A.trace‖ ≤ M * a := h.2 (traceLinearMap (Finset I) ℂ ℂ) M hm.1 hm.2

theorem Cost.insert {β M : ℝ} (h : Cost K 0 A a) (hm : Envelope K β M) (hb : 0 ≤ β) :
    ‖(exp (β • K) * A).trace‖ ≤ M * a := by
  have hc := (Cost.delay K hb).mul h
  rw [add_zero,one_mul] at hc
  exact hc.trace hm

end Exciton.Cold
