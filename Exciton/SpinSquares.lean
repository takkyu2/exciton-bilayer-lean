module

public import Exciton.SpinHalfSteps

/-! The two ordered products of a spin ladder with its adjoint. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Coupled

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {n k m : ℕ} {t s b c u : ℝ} {z w : ℂ}

def height (n : ℕ) : ℂ := (n:ℂ)*((n:ℂ)+2)/4

theorem up_square (i : At n) :
    ((raise n)ᴴ * raise n) i i = (pace i:ℂ)^2 := by
  rw [Matrix.mul_apply]
  by_cases hi : i.val < n
  · let j : At n := ⟨i.val+1,by omega⟩
    rw [sum_eq_single j]
    · rw [descend,rise,ite_eq_left rfl,sq]
    · intro l _ hl
      rw [descend,ite_eq_right (fun h => hl (Fin.ext h)),zero_mul]
    simp
  have h (j : At n) : j.val ≠ i.val+1 := by omega
  simp only [descend,ite_eq_right (h _),zero_mul,sum_const_zero,scatter]
  rw [show i.val = n by omega,sub_self,mul_zero]

theorem down_square (i : At n) :
    (raise n * (raise n)ᴴ) i i = (i.val:ℂ)*((n:ℂ)-i.val+1) := by
  rw [Matrix.mul_apply]
  by_cases hi : i.val = 0
  · have h (j : At n) : i.val ≠ j.val+1 := by omega
    simp only [rise,ite_eq_right (h _),zero_mul,sum_const_zero]
    rw [hi,Nat.cast_zero,zero_mul]
  let j : At n := ⟨i.val-1,by omega⟩
  have he : i.val = j.val+1 := by simp only [j]; omega
  rw [sum_eq_single j]
  · rw [rise,descend,ite_eq_left he,← sq,scatter,he]
    push_cast
    ring
  · intro l _ hl
    have hn : i.val ≠ l.val+1 := fun h => hl (Fin.ext (by omega))
    rw [rise,ite_eq_right hn,zero_mul]
  simp

theorem raise_lower (n : ℕ) :
    (raise n)ᴴ * raise n = height n • (1:Mat (At n)) - zed n * zed n - zed n := by
  ext i j
  by_cases he : i = j
  · subst j
    rw [up_square,scatter]
    simp [zed,coord,height]
    ring
  have h (l : At n) : (raise n)ᴴ i l * raise n l j = 0 := by
    rw [descend,rise]
    split_ifs with h₁ h₂
    · exact (he (Fin.ext (by omega))).elim
    all_goals simp
  rw [Matrix.mul_apply]
  simp only [h,sum_const_zero]
  simp [zed,he]

theorem lower_raise (n : ℕ) :
    raise n * (raise n)ᴴ = height n • (1:Mat (At n)) - zed n * zed n + zed n := by
  ext i j
  by_cases he : i = j
  · subst j
    rw [down_square]
    simp [zed,coord,height]
    ring
  have h (l : At n) : raise n i l * (raise n)ᴴ l j = 0 := by
    rw [rise,descend]
    split_ifs with h₁ h₂
    · exact (he (Fin.ext (by omega))).elim
    all_goals simp
  rw [Matrix.mul_apply]
  simp only [h,sum_const_zero]
  simp [zed,he]

end Coupled

end Exciton
