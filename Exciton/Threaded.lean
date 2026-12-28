module

public import Exciton.SpinLaw

/-! An arbitrary nonzero complex counterflow parameter in a common contact direction. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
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

def threaded (C : Matrix X Y ℂ) (z : ℂ) :=
  -(z • liftField (bridge C) + z⁻¹ • (liftField (bridge C))ᴴ)

theorem threaded_one (C : Matrix X Y ℂ) : threaded C 1 = perturb C := by
  simp [threaded,perturb]

theorem threaded_adj (C : Matrix X Y ℂ) (z : ℂ) (hz : conj z = z⁻¹) :
    (threaded C z).IsHermitian := by
  simp only [IsHermitian,threaded,conjTranspose_neg,conjTranspose_add,conjTranspose_smul,
    Complex.star_def,hz,map_inv₀,inv_inv,conjTranspose_conjTranspose,add_comm]

theorem threaded_vanish (h : Connected g U) (k : Connected f U) (L : Finset X) (O' : Finset Y)
    (C : Matrix X Y ℂ) (z : ℂ) :
    (productFrame h k L O')ᴴ * threaded C z * productFrame h k L O' = 0 := by
  ext i j
  rw [compress_product,threaded,neg_mulVec,add_mulVec,smul_mulVec,smul_mulVec,dotProduct_neg,
    dotProduct_add,dotProduct_smul,dotProduct_smul,pair_adj,(grade_hop C).odd,(grade_hop C).odd,
    map_zero,smul_zero,smul_zero,add_zero,neg_zero]; rfl

omit [DecidableEq X] [DecidableEq Y] in
theorem via_thread {G : Mat (Both X Y)} (h : G.IsHermitian) (A : Mat (Both X Y))
    {z : ℂ} (hz : z ≠ 0) :
    via G (-(z • A + z⁻¹ • Aᴴ)) =
      stays G A + z^2 • via G A + (z⁻¹)^2 • (via G A)ᴴ := by
  simp only [via,stays,Matrix.neg_mul,Matrix.mul_neg,neg_neg,Matrix.add_mul,Matrix.mul_add,
    conjTranspose_mul,conjTranspose_neg,h.eq,Matrix.mul_assoc,Matrix.smul_mul,Matrix.mul_smul,
    smul_add,smul_smul,mul_inv_cancel₀ hz,inv_mul_cancel₀ hz,smul_neg,one_smul,sq]
  abel

def twistedH (g : Net X E) (f : Net Y R) (U : ℝ) (C : Matrix X Y ℂ) (z : ℂ) :=
  via (green (unionH_hermitian g f U)) (threaded C z)

theorem twisted_eq (g : Net X E) (f : Net Y R) (U : ℝ) (C : Matrix X Y ℂ)
    {z : ℂ} (hz : z ≠ 0) :
    twistedH g f U C z = returns g f U C + z^2 • orientation g f U C +
      (z⁻¹)^2 • (orientation g f U C)ᴴ :=
  via_thread (green_hermitian _) _ hz


end Virtual

end Exciton
