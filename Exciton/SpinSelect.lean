module

public import Exciton.SpinGrade

/-! Selection rules follow even before restriction to a ground multiplet. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Magnet Cold Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y E R : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype E] [Fintype R] {g : Net X E} {f : Net Y R}
    {m n : ℕ} {U : ℝ} {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}
    {M : Mat (Fixed X m)} {P : Mat (Fixed Y n)}
    {N : Mat (Fixed X (m+1))} {Q : Mat (Fixed Y (n+1))}
variable {a b : ℕ} {T : Mat (Fixed X a)} {W : Mat (Fixed Y b)}
    {A : Mat (Both X Y)} {r : ℤ}

theorem Graded.restrict (ha : Graded A r)
    (he : star (population T W) ⬝ᵥ A *ᵥ population M P ≠ 0) (u v : ℝ) :
    2 * (u*a+v*b) - 2 * (u*m+v*n) = r * (u-v) := by
  have ht := congrArg (fun B => star (population T W) ⬝ᵥ B *ᵥ population M P) (ha u v)
  have hb (B D : Mat (Both X Y)) : bracket B D = B*D-D*B := rfl
  have hf : star (balance X Y u v *ᵥ population T W) ⬝ᵥ A *ᵥ population M P =
      star (population T W) ⬝ᵥ balance X Y u v *ᵥ A *ᵥ population M P := by
    rw [inner_swap,(balance_hermitian ..).eq]
  rw [hb,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,dotProduct_sub,← hf,
    balance_population,balance_population,star_smul,Complex.star_def,Complex.conj_ofReal,
    smul_dotProduct,mulVec_smul,dotProduct_smul,← Complex.coe_smul,smul_mulVec,
    dotProduct_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,← sub_mul] at ht
  exact Complex.ofReal_injective (by rw [Complex.ofReal_sub]; exact mul_right_cancel₀ he ht)

theorem Graded.select (ha : Graded A r)
    (he : star (population T W) ⬝ᵥ A *ᵥ population M P ≠ 0) :
    2 * (a:ℤ) - 2 * m = r ∧ 2 * (b:ℤ) - 2 * n = -r := by
  have hx := ha.restrict he 1 0
  have hy := ha.restrict he 0 1
  simp only [one_mul,zero_mul,zero_add,add_zero,sub_zero,zero_sub,mul_one,mul_neg] at hx hy
  constructor
  · exact_mod_cast hx
  exact_mod_cast hy

theorem Graded.neutral (ha : Graded A 0)
    (he : star (population T W) ⬝ᵥ A *ᵥ population M P ≠ 0) : a = m ∧ b = n := by
  have := ha.select he; omega

theorem Graded.forward (ha : Graded A 2)
    (he : star (population T W) ⬝ᵥ A *ᵥ population M P ≠ 0) : a = m+1 ∧ n = b+1 := by
  have := ha.select he; omega

theorem Graded.odd (ha : Graded A 1) (T : Mat (Fixed X a)) (W : Mat (Fixed Y b))
    (M : Mat (Fixed X m)) (P : Mat (Fixed Y n)) :
    star (population T W) ⬝ᵥ A *ᵥ population M P = 0 := by
  by_contra he
  have := ha.select he
  omega


end Virtual

end Exciton
