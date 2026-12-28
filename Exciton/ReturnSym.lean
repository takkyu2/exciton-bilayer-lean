module

public import Exciton.StayRotate

/-! A transfer commutator gives both longitudinal differences of the return operator. -/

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

variable {δ : ℝ}

def returns (g : Net X E) (f : Net Y R) (U : ℝ) (C : Matrix X Y ℂ) :=
  stays (green (unionH_hermitian g f U)) (liftField (bridge C))

theorem green_hermitian {I : Type} [Fintype I] [DecidableEq I] {A : Mat I}
    (h : A.IsHermitian) : (green h).IsHermitian := by
  have he : star (fun i => (h.eigenvalues i:ℂ)⁻¹) = (fun i => (h.eigenvalues i:ℂ)⁻¹) := by
    funext i; simp
  simp [green,diagFun,IsHermitian,Matrix.mul_assoc,he]

theorem returns_X (hs : Alternating g L) (ks : Alternating f O') (U : ℝ)
    (hc : Aligned L O' C δ) :
    bracket (returns g f U C) (riseX L) =
      δ • bracket (orientation g f U C) (riseY O') :=
  differentiate (commute_X L C) (commute_greenX hs f U) (commute_greenY g ks U) hc.swap

theorem returns_Y (hs : Alternating g L) (ks : Alternating f O') (U : ℝ)
    (hc : Aligned L O' C δ) :
    bracket (returns g f U C) (riseY O')ᴴ =
      δ • bracket (orientation g f U C) (riseX L)ᴴ := by
  have hy := commAdj (commute_greenY g ks U)
  have hx := commAdj (commute_greenX hs f U)
  have hv := commAdj (commute_Y O' C)
  rw [(green_hermitian _).eq] at hx hy
  rw [conjTranspose_conjTranspose] at hv
  exact differentiate hv hy hx (back_swap hc.swap hc.sign)

theorem returns_hermitian (g : Net X E) (f : Net Y R) (U : ℝ) (C : Matrix X Y ℂ) :
    (returns g f U C).IsHermitian := by
  simp only [IsHermitian,returns,stays,conjTranspose_neg,conjTranspose_add,
    conjTranspose_mul,conjTranspose_conjTranspose,(green_hermitian _).eq,Matrix.mul_assoc]


end Virtual

end Exciton
