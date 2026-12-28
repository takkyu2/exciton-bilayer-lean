module

public import Exciton.CircleSymmetry
public import Exciton.Pattern
public import Exciton.Summability

/-! Cell translations including the periodic wrap on the repeated microscopic torus. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]
variable {K ρ : ι → ℝ} {ε : ℝ} {L : ℕ} {W : (Point N → ℝ) → ℝ}

def shiftCell (P : ι → ℕ) [∀ i, NeZero (P i)] (t : Point N) : Equiv.Perm (Box P N) :=
  (coordinates P N).trans ((Equiv.prodCongr (Equiv.refl _) (Equiv.addRight t)).trans
    (coordinates P N).symm)

theorem coordinates_shift (P : ι → ℕ) [∀ i, NeZero (P i)] (t : Point N) (x : Box P N) :
    coordinates P N (shiftCell P t x) = (within P N x,cell P N x + t) := by
  simp only [shiftCell,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

theorem internal_shift (P : ι → ℕ) [∀ i, NeZero (P i)] (t : Point N) (x : Box P N) :
    within P N (shiftCell P t x) = within P N x :=
  congrArg Prod.fst (coordinates_shift P t x)

theorem cell_shift (P : ι → ℕ) [∀ i, NeZero (P i)] (t : Point N) (x : Box P N) :
    cell P N (shiftCell P t x) = cell P N x + t :=
  congrArg Prod.snd (coordinates_shift P t x)

theorem equivariant_tip (P : ι → ℕ) [∀ i, NeZero (P i)] (t : Point N)
    (x : Box P N) (i : ι) : tip (shiftCell P t x,i) = shiftCell P t (tip (x,i)) := by
  apply cell_ext (P:=P) (N:=N)
  · simp only [cell_shift,cell_tip,boundary_iff,internal_shift]
    split
    · simp [tip,add_right_comm]
    rfl
  rw [internal_value,internal_shift,internal_shift,internal_value]

theorem translate_pair (hN : ∀ i, 3 ≤ N i) (w : Edge P → ℝ)
    (m : ℕ) (U β : ℝ) (t : Point N) (x y : Box P N) :
    G (grid (repeatCell P N w)) m U β 0 (shiftCell P t x) (shiftCell P t y) =
      G (grid (repeatCell P N w)) m U β 0 x y := by
  have hs : Magnet.Symmetry (grid (repeatCell P N w)) (shiftCell P t)
      (Equiv.prodCongr (shiftCell P t) (Equiv.refl _)) := by
    refine ⟨fun z => equivariant_tip P t z.1 z.2,fun _ => rfl,?_⟩
    rintro ⟨x,i⟩
    change w (within P N (shiftCell P t x),i) = w (within P N x,i)
    rw [internal_shift]
  exact hs.pair (proper (fun i => (hN i).trans
    (Nat.le_mul_of_pos_left _ (NeZero.pos (P i)))) _) _ _ _ _ _

end Torus

end Exciton
