module

public import Exciton.PoleResult

/-! Only sites of positive zero-mode weight can contribute to the projected contact. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Fermi

open Cold Weak Magnet Virtual Circuit
open scoped ComplexOrder ComplexConjugate MatrixOrder Kronecker
variable {X I J E : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [Fintype E] {g : Net X E} {L : Finset X}
    {x y z : X} {U t b γ a : ℝ} {A B C P : Mat I} {K M N : Mat (Finset X)} {H : Mat (Fock X)}

open Thermal
variable {m n k : ℕ} {D : Mat (Fock X)}

variable {Y R : Type} [Fintype Y] [DecidableEq Y] [Fintype R]
    {f : Net Y R} {O' : Finset Y} {C B' : Matrix X Y ℂ} {Q : Mat (Both X Y)}

variable {B₀ C₀ : Matrix X Y ℂ} {r s : ℝ}


theorem weight_row (g : Net X E) (x : X) :
    weightAt g x = ∑ y, ‖zeroBand g x y‖^2 := by
  simp_rw [← gram_entry]
  rw [← Complex.re_sum,← Matrix.mul_apply,(zero_cut g).adj.eq,(zero_cut g).square]
  rfl

theorem zero_row (hx : weightAt g x = 0) (y : X) : zeroBand g x y = 0 := by
  rw [weight_row] at hx
  simpa using (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hx y (mem_univ _)

theorem zero_column (hx : weightAt g x = 0) (y : X) : zeroBand g y x = 0 := by
  rw [← (zero_cut g).adj.eq,conjTranspose_apply,zero_row hx,star_zero]

theorem restriction_left (g : Net X E) (f : Net Y R) (C : Matrix X Y ℂ) :
    zeroBand g * restricted g f C = restricted g f C := by
  rw [restricted,← Matrix.mul_assoc,← Matrix.mul_assoc,(zero_cut g).square]

theorem restriction_right (g : Net X E) (f : Net Y R) (C : Matrix X Y ℂ) :
    restricted g f C * zeroBand f = restricted g f C := by
  rw [restricted,Matrix.mul_assoc _ (zeroBand f),(zero_cut f).square]

theorem active_weights (hc : restricted g f C = C) (x : X) (y : Y) (hh : C x y ≠ 0)
    (hx : MinWeight g a) (hy : MinWeight f a) : a ≤ weightAt g x ∧ a ≤ weightAt f y := by
  have hl : zeroBand g * C = C := by
    simpa only [hc] using restriction_left g f C
  have hr : C * zeroBand f = C := by
    simpa only [hc] using restriction_right g f C
  constructor
  · refine (hx x).resolve_left fun he => hh ?_
    rw [← hl,Matrix.mul_apply]
    simp [zero_row he]
  refine (hy y).resolve_left fun he => hh ?_
  rw [← hr,Matrix.mul_apply]
  simp [zero_column he]

end Fermi

end Exciton
