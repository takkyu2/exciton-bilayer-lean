module

public import Exciton.Isolate

/-! The physical parity of a component is odd exactly on its own fermion fields. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Embed

open Cold Weak Virtual Magnet Circuit
open scoped ComplexOrder ComplexConjugate Kronecker
variable {X Y Z E R : Type} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype E] [Fintype R]
    {p : X → Z} {q : Y → Z} {x x' : X} {y y' : Y} {z z' : Z}
    {g : Net X E} {f : Net Y R} {m n : ℕ} {U γ : ℝ}
    {L : Finset X} {O' : Finset Y} {C : Matrix X Y ℂ}
variable {e : X ⊕ Y ≃ Z} {M : Change X Y Z}


def localSign (M : Change X Y Z) := corner M (parity X ⊗ₖ (1:Mat (Finset Y)))

structure Signs (D : Z → Prop) (S : Mat (Finset Z)) : Prop where
  adj : S.IsHermitian
  inside : ∀ z b, D z → Flips S (bit z b)
  outside : ∀ z b, ¬D z → Commute S (bit z b)

namespace Place
variable (h : Place e M)
include h

theorem through_sign :
    Through M (parity X ⊗ₖ (1:Mat (Finset Y))) (localSign M) := by
  rw [Through,localSign,corner,← Matrix.mul_assoc,← Matrix.mul_assoc,h.onto,Matrix.one_mul]

theorem sign_in (x : X) (b : Bool) :
    Flips (localSign M) (bit (e (.inl x)) b) := by
  have hn (A : Mat (Finset X)) : (-A) ⊗ₖ (1:Mat (Finset Y)) = -(A ⊗ₖ 1) := by
    ext
    simp only [kroneckerMap_apply,Matrix.neg_apply,neg_mul]
  have ha := h.through_sign.mul (h.agree (.inl x) b)
  have hb := ((h.agree (.inl x) b).mul h.through_sign).neg
  apply faithful h.iso ha
  cases b <;> simp only [orders,fields,Sum.elim_inl,conjTranspose_kronecker,conjTranspose_one,
    Bool.false_eq_true,ite_false,ite_true,bit_adj,Bool.not_true,← mul_kronecker_mul,
    Matrix.mul_one,parity_bit,hn] at hb ⊢ <;> exact hb

theorem sign_out (y : Y) (b : Bool) :
    Commute (localSign M) (bit (e (.inr y)) b) := by
  have ha := h.through_sign.mul (h.agree (.inr y) b)
  have hb := (h.agree (.inr y) b).mul h.through_sign
  apply faithful h.iso ha
  cases b <;> simp only [orders,fields,Sum.elim_inr,conjTranspose_kronecker,parity_adj,
    Bool.false_eq_true,ite_false,ite_true,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
    at hb ⊢ <;> exact hb

theorem signs : Signs (fun z => z ∈ Set.range (e ∘ Sum.inl)) (localSign M) := by
  refine ⟨corner_adj ?_ M,?_,?_⟩
  · rw [IsHermitian,conjTranspose_kronecker,parity_adj,conjTranspose_one]
  · rintro _ b ⟨x,rfl⟩
    exact h.sign_in x b
  intro z b hz
  obtain ⟨x|y,rfl⟩ := e.surjective z
  · exact (hz ⟨x,rfl⟩).elim
  exact h.sign_out y b

end Place


end Embed

end Exciton
