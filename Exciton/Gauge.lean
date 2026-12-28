module

public import Exciton.Tilt

/-! The gauge estimate charges only the first layer. The elementary cosh bound
follows quantum_bkt/QXY/Gauge.lean (Kou Misaki, Apache-2.0). -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

open NormedSpace
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E]
variable {g : Net X E} {m : ℕ} {β : ℝ}

def grad (g : Net X E) (u : X → ℝ) (e : E) := u (g.dst e) - u (g.src e)
def price (g : Net X E) (u : X → ℝ) : ℝ :=
  ∑ e, |g.amp e| * (Real.cosh (grad g u e) - 1)

theorem loss_walk (g : Net X E) (m : ℕ) (A : E → ℝ) (u : X → ℝ) :
    Bound (loss (potential m u) (walk g m A ⊗ₖ 1)) (price g u) := by
  rw [walk,kron_sum_left,map_sum,price]
  apply Bound.sum
  intro e _
  rw [smul_kronecker,map_smul,loss_hop]
  have h := (((O_bound m (g.dst e) (g.src e)).left (K := Fixed X m)).smul
    ((Real.cosh (grad g u e) - 1 : ℝ) : ℂ)).smul (weight (g.amp e) (A e))
  rwa [weight_abs,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh _)),mul_one] at h

theorem loss_kinetic (g : Net X E) (m : ℕ) (A : E → ℝ) (u : X → ℝ) :
    Bound (loss (potential m u) (kinetic g m A ⊗ₖ 1)) (2 * price g u) := by
  have h := loss_walk g m A u
  have he : (walk g m A)ᴴ ⊗ₖ (1 : Mat (Fixed X m)) = (walk g m A ⊗ₖ 1)ᴴ := by
    rw [conjTranspose_kronecker,conjTranspose_one]
  rw [kinetic,add_kronecker,he,map_add,loss_adj,two_mul]
  exact h.add h.adj

theorem loss_H (hg : Proper g) (m : ℕ) (U : ℝ) (A B : E → ℝ) (u : X → ℝ) :
    loss (potential m u) (H g m U A B) =
      -loss (potential m u) (kinetic g m A ⊗ₖ 1) := by
  rw [H_pair hg]
  simp only [map_add,map_sub,map_neg,loss_other,loss_real,map_smul,loss_one,map_sum,loss_hop,
    sub_self,Real.cosh_zero,Complex.ofReal_zero,zero_smul,sum_const_zero,smul_zero,
    sub_zero,add_zero]

theorem gauge_bound (hg : Proper g) (hm : m ≤ Fintype.card X)
    (U : ℝ) (hb : 0 ≤ β) (A : E → ℝ) (x y : X) (u : X → ℝ) :
    ‖G g m U β A x y‖ ≤ Real.exp (β * (2 * price g u) - (u y - u x)) := by
  let _ := fixed_nonempty hm
  let M := (-β) • H g m U A A
  let p := potential m u
  let N := block m (exciton x * (exciton y)ᴴ)
  have hM : M.IsHermitian := H_scale ..
  have hl : Bound (loss p M) (β * (2 * price g u)) := by
    rw [show loss p M = (-β) • loss p (H g m U A A) from loss_real .., loss_H hg]
    simpa only [abs_neg,abs_of_nonneg hb] using (loss_kinetic g m A u).neg.real (-β)
  have hN : shifted p N = (Real.exp (u x - u y) : ℂ) • N := by
    unfold N p
    rw [block_exciton,shifted_hop]
  have ht := shifted_trace p M N
  rw [hN,Matrix.mul_smul,trace_smul,smul_eq_mul] at ht
  have le := insertion (excitation_bound m x y) zero_le_one (shifted p M)
  rw [shifted_symm p hM,one_mul] at le
  have hc := pressure_cost hM (loss_hermitian p hM) hl
  have he := le.trans hc
  have hz := Z_pos g hm U β A A
  rw [G,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hz,div_le_iff₀ hz]
  change ‖(exp M * N).trace‖ ≤ _
  rw [← ht,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    ← neg_sub (u x) (u y),sub_neg_eq_add,Real.exp_add]
  rw [mul_comm (Real.exp (β * _)),mul_assoc]
  exact mul_le_mul_of_nonneg_left he (Real.exp_pos _).le

theorem cosh_loss {x : ℝ} (h : |x| ≤ 1) : Real.cosh x - 1 ≤ x ^ 2 := by
  have h₁ : |x ^ 2 / 2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith [sq_abs x, pow_le_pow_left₀ (abs_nonneg x) h 2]
  refine (sub_le_sub_right (Real.cosh_le_exp_half_sq x) 1).trans ?_
  have e := (le_abs_self _).trans (Real.abs_exp_sub_one_le h₁)
  rw [abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / 2)] at e
  linarith


theorem gauge_dirichlet (hg : Proper g) (hm : m ≤ Fintype.card X)
    (U : ℝ) (hb : 0 ≤ β) (A : E → ℝ) (x y : X) (u : X → ℝ)
    (hu : ∀ e, |grad g u e| ≤ 1) {t : ℝ} (ht : ∀ e, |g.amp e| ≤ t) :
    ‖G g m U β A x y‖ ≤ Real.exp (2 * β * t * (∑ e, grad g u e ^ 2) - (u y - u x)) := by
  refine (gauge_bound hg hm U hb A x y u).trans (Real.exp_le_exp.mpr (sub_le_sub ?_ le_rfl))
  rw [show 2 * β * t * (∑ e, grad g u e ^ 2) = β * (2 * (t * (∑ e, grad g u e ^ 2))) by ring]
  apply mul_le_mul_of_nonneg_left _ hb
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [price,mul_sum]
  exact sum_le_sum fun e _ => mul_le_mul (ht e) (cosh_loss (hu e))
    (sub_nonneg.mpr (Real.one_le_cosh _)) ((abs_nonneg _).trans (ht e))

end Exciton
