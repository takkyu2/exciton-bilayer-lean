module

public import Exciton.MirrorSigns

/-! Complementing the full occupation string with the Jordan–Wigner and bipartite signs. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Mirror
open Magnet
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {g : Net X E}
    {m n : ℕ} {x y : X} {L : Finset X}

omit [Fintype X] in
theorem paint_sq (L : Finset X) (x : X) : color L x * color L x = 1 := by
  unfold color
  split <;> simp

theorem opposite_bit (x : X) (s : Finset X) : flipAt x sᶜ = (flipAt x s)ᶜ := by
  ext y
  by_cases h : y = x
  · subst y; simp
  simp [flip_other h]

theorem jw_dual (x : X) (s : Finset X) : jw x sᶜ = jw x univ * jw x s := by
  have h : jw x s * jw x sᶜ = jw x univ := by
    let p := fun y => Fintype.equivFin X y < Fintype.equivFin X x
    have hl (t : Finset X) : jw x t = ∏ y ∈ t, if p y then (-1 : ℂ) else 1 := by
      rw [← prod_filter,prod_const]
      rfl
    rw [hl,hl,hl,prod_mul_prod_compl]
  rw [← h,mul_right_comm,jw_sq,one_mul]

def factor (L : Finset X) (x : X) := color L x * jw x univ
def label (L s : Finset X) := ∏ x ∈ s, factor L x

theorem factor_sq (L : Finset X) (x : X) : factor L x * factor L x = 1 := by
  rw [factor,mul_mul_mul_comm,paint_sq,jw_sq,mul_one]

theorem label_sq (L s : Finset X) : label L s * label L s = 1 := by
  simp only [label,← prod_mul_distrib,factor_sq,prod_const_one]

theorem update (L : Finset X) (x : X) (s : Finset X) :
    label L (flipAt x s) = factor L x * label L s := by
  by_cases h : x ∈ s
  · have he : label L s = factor L x * label L (s.erase x) := (mul_prod_erase _ _ h).symm
    rw [flipAt,ite_eq_left h,he,← mul_assoc,factor_sq,one_mul]
  simp [label,flipAt,h]

def reflect (L : Finset X) : Signs (Finset X) (Finset X) where
  e := ⟨fun s => sᶜ,fun s => sᶜ,compl_compl,compl_compl⟩
  s := label L
  sq := label_sq L

theorem reflect_bit (L : Finset X) (x : X) (b : Bool) :
    (reflect L).change (bit x b) = color L x • bit x (!b) := by
  ext s t
  rw [Signs.entry,Matrix.smul_apply,smul_eq_mul,bit_apply,bit_apply]
  change label L s * label L t *
    (if decide (x ∈ sᶜ) = b ∧ tᶜ = flipAt x sᶜ then jw x sᶜ else 0) = _
  have hi (u : Finset X) : tᶜ = uᶜ ↔ t = u :=
    ⟨fun h => by simpa using congrArg (fun s : Finset X => sᶜ) h, by rintro rfl; rfl⟩
  simp only [opposite_bit,hi,jw_dual]
  have he : decide (x ∈ sᶜ) = b ↔ decide (x ∈ s) = !b := by cases b <;> simp
  simp only [he]
  split
  · next h =>
      rw [h.2,update,mul_left_comm (label L s) (factor L x),label_sq,mul_one,factor,
        mul_assoc,← mul_assoc (jw x univ),jw_sq,one_mul]
  rw [mul_zero,mul_zero]

end Mirror

end Exciton
