module

public import Exciton.DirectedRise

/-! Matched or opposite sublattice contacts with arbitrary real amplitudes. -/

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

structure Aligned (L : Finset X) (O' : Finset Y) (C : Matrix X Y ℂ) (δ : ℝ) : Prop where
  real : ∀ x y, C x y = ((C x y).re:ℂ)
  color_eq : ∀ x y, C x y ≠ 0 → color L x = δ * color O' y
  sign : δ * δ = 1

theorem Aligned.expand (hc : Aligned L O' C δ) :
    liftField (bridge C) = ∑ x, ∑ y, (C x y).re •
      liftField (fields X Y (.inl x) * (fields X Y (.inr y))ᴴ) := by
  rw [bridge_fields,lift_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [lift_sum]
  refine sum_congr rfl fun y _ => ?_
  conv => lhs; rw [hc.real x y,Complex.coe_smul,lift_real]

theorem Aligned.swap (hc : Aligned L O' C δ) :
    bracket (liftField (bridge C))ᴴ (riseX L) = δ • bracket (liftField (bridge C)) (riseY O') := by
  have h : ∀ A B : Mat (Both X Y), bracket A B = -bracket B A := by
    intro A B
    change A*B-B*A = -(B*A-A*B)
    rw [neg_sub]
  rw [hc.expand,h,h _ (riseY O')]
  simp only [conjTranspose_sum,conjTranspose_smul,star_trivial,lift_adj,conjTranspose_mul,
    conjTranspose_conjTranspose,map_sum,bracket_real,smul_neg,Finset.smul_sum]
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases he : C x y = 0
  · simp [he]
  rw [h (riseX L),h (riseY O'),riseX,riseY,(fields_car X Y).sum_action,
    (fields_car X Y).sum_action]
  simp only [toneX,toneY,Sum.elim_inl,Sum.elim_inr,hc.color_eq x y he,
    ← Complex.coe_smul,smul_neg,smul_smul]
  rw [add_comm (channel _ _)]
  module


end Virtual

end Exciton
