module

public import Exciton.SpinLaw

/-! Both scalar offsets in a second-order contact are real. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Virtual

open Cold Weak Magnet Virtual
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {X I J E : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype E] {g : Net X E} {L : Finset X}
    {x y z : X} {U t b γ a : ℝ} {A B C P : Mat I} {K M N : Mat (Finset X)} {H : Mat (Fock X)}


variable {m n k : ℕ} {D : Mat (Fock X)}

variable {Y R : Type} [Fintype Y] [DecidableEq Y] [Fintype R]
    {f : Net Y R} {O' : Finset Y} {C B' : Matrix X Y ℂ} {Q : Mat (Both X Y)}

variable {B₀ C₀ : Matrix X Y ℂ} {r s : ℝ}


omit [DecidableEq I] in
theorem real_form (h : A.IsHermitian) (v : I → ℂ) :
    conj (star v ⬝ᵥ A *ᵥ v) = star v ⬝ᵥ A *ᵥ v := by
  have ht : star (A *ᵥ v) = star v ᵥ* A := by rw [star_mulVec,h.eq]
  calc
    _ = star (A *ᵥ v) ⬝ᵥ v := by
      simp only [dotProduct,map_sum,map_mul,Pi.star_apply,Complex.star_def]
      simp [mul_comm]
    _ = _ := by rw [ht,dotProduct_mulVec]

theorem closed_real (h : Connected g U) (k : Connected f U)
    (L : Finset X) (O' : Finset Y) (C : Matrix X Y ℂ) :
    conj (closedShift h k L O' C) = closedShift h k L O' C :=
  real_form (returns_hermitian g f U C) _

theorem offset_real (h : Connected g U) (k : Connected f U)
    (hx : Lᶜ.card < L.card) (hy : O'ᶜ.card < O'.card)
    (hc : C ≠ 0) (δ : ℝ) :
    conj (Virtual.offset h k hx hy C δ) = Virtual.offset h k hx hy C δ := by
  have hw := Complex.conj_eq_iff_im.mpr (Complex.pos_iff.mp (bond_pos h k hx hy hc)).2.symm
  have hr := closed_real h k L O' C
  unfold closedShift at hr
  simp only [Virtual.offset,map_sub,hr,longitudinal,map_mul,map_div₀,hw,map_ofNat,
    Complex.conj_ofReal,map_natCast]

end Virtual

end Exciton
