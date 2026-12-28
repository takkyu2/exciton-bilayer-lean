module

public import Exciton.DoubleTilt

/-! The gauge cost is exactly a change of scalar hopping strengths. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace SoftTwist

open scoped ComplexOrder ComplexConjugate Kronecker
open Embed Layout
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {g : Net X E}
    {m : ℕ} {U β : ℝ} {x y : X}

def boost (g : Net X E) (u : X → ℝ) := dial g (fun e => Real.cosh (grad g u e))

theorem stretch_walk (m : ℕ) (u : X → ℝ) (g : Net X E) :
    stretch m u (walk g m 0 ⊗ₖ 1) = walk (boost g u) m 0 ⊗ₖ (1:Mat (Fixed X m)) ∧
    stretch m u (1 ⊗ₖ walk g m 0) = (1:Mat (Fixed X m)) ⊗ₖ walk (boost g u) m 0 := by
  simp only [walk,kron_sum_left,kron_sum_right,map_sum,smul_kronecker,kronecker_smul,
    map_smul,stretch_left,stretch_right,smul_smul,boost,dial,weight,grad,Pi.zero_apply,
    Complex.ofReal_mul,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one]
  simp only [mul_comm (↑(g.amp _) : ℂ),and_self]

theorem stretch_H (hg : Proper g) (m : ℕ) (U : ℝ) (u : X → ℝ) :
    stretch m u (H g m U 0 0) = H (boost g u) m U 0 0 := by
  have hl (x : Net X E) :
      kinetic x m 0 ⊗ₖ (1:Mat (Fixed X m)) =
        walk x m 0 ⊗ₖ 1 + (walk x m 0 ⊗ₖ (1:Mat (Fixed X m)))ᴴ := by
    simp [kinetic,add_kronecker,conjTranspose_kronecker]
  have hr (x : Net X E) :
      (1:Mat (Fixed X m)) ⊗ₖ kinetic x m 0 =
        1 ⊗ₖ walk x m 0 + ((1:Mat (Fixed X m)) ⊗ₖ walk x m 0)ᴴ := by
    simp [kinetic,kronecker_add,conjTranspose_kronecker]
  have hP (x : X) : stretch m u (O m x x ⊗ₖ O m x x) = O m x x ⊗ₖ O m x x := by
    rw [O_diag,diagonal_kronecker_diagonal,stretch_diag]
  have ho : stretch m u 1 = 1 := by simp [stretch]
  have hs (M) : stretch m u (U • M) = U • stretch m u M := by
    rw [← Complex.coe_smul,map_smul,Complex.coe_smul]
  rw [H_pair hg,H_pair (g:=boost g u) hg]
  simp only [neg_zero,hl,hr,map_add,map_sub,map_neg,stretch_adj,(stretch_walk m u g).1,
    (stretch_walk m u g).2,hs,map_smul,ho,map_sum,hP]

theorem gauge_ratio (hg : Proper g) (hm : m ≤ Fintype.card X) (U β : ℝ)
    (u : X → ℝ) (x y : X) :
    ‖G g m U β 0 x y‖ ≤ Real.exp (2*(u x - u y)) *
      Z (boost g u) m U β 0 0 / Z g m U β 0 0 := by
  let _ := fixed_nonempty hm
  let M := (-β) • H g m U 0 0
  let p := both m u
  let N := block m (exciton x * (exciton y)ᴴ)
  have hN : shifted p N = (Real.exp (2*(u x - u y)) : ℂ) • N := by
    unfold N p
    rw [block_exciton,both_shift]
  have hs : symmPart (shifted p M) = (-β) • H (boost g u) m U 0 0 := by
    rw [shifted_symm p (H_scale ..),← stretch_H hg]
    simp only [stretch,LinearMap.add_apply,LinearMap.id_apply,p,loss_real,smul_add]
  have ht := shifted_trace p M N
  rw [hN,Matrix.mul_smul,trace_smul,smul_eq_mul] at ht
  have he := insertion (excitation_bound m x y) zero_le_one (shifted p M)
  rw [hs,one_mul] at he
  rw [G,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Z_pos g hm ..)]
  refine div_le_div_of_nonneg_right ?_ (Z_pos g hm ..).le
  change ‖(exp M * N).trace‖ ≤ _
  rw [← ht,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left he (Real.exp_pos _).le

end SoftTwist

end Exciton
