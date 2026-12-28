module

public import Exciton.EmptyMode

/-! The four on-site states, and the set of contractions into their local vacuum. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

variable {I : Type} [Fintype I] [DecidableEq I]
    {K A B D P F H R : Op I} {n m k : ℕ} {s t u M : ℝ} {x y z : I} {p : Bool}
    {f : Op I →ₗ[ℂ] ℂ} {S : I → Prop}


theorem single_product (h : x ≠ y) : singleUp x y * singleDn x y = filled x * hollow y := by
  have hsq : hollow y * hollow y = hollow y := by
    conv_lhs => rhs; unfold hollow
    rw [← Matrix.mul_assoc,hollow_down]; rfl
  rw [singleUp,singleDn,Matrix.mul_assoc,← Matrix.mul_assoc (hollow y),hsq,
    hollow_through h.symm,filled,Matrix.mul_assoc]

theorem double_product (h : x ≠ y) : doubleUp x y * doubleDn x y = filled x * filled y := by
  change _ = bit x true * bit x false * filled y
  rw [doubleUp,doubleDn,Matrix.mul_assoc,← Matrix.mul_assoc (bit y true)]
  change bit x true * (filled y * bit x false) = _
  rw [filled_through h.symm,Matrix.mul_assoc]

theorem site_identity (h : x ≠ y) : hollow x * hollow y =
    1 - singleUp x y * singleDn x y - singleUp y x * singleDn y x - doubleUp x y * doubleDn x y := by
  rw [single_product h,single_product h.symm,double_product h,hollow_eq,hollow_eq]
  have he : filled y * filled x = filled x * filled y := by
    conv_lhs => rhs; unfold filled
    rw [← Matrix.mul_assoc,filled_through h.symm,Matrix.mul_assoc,filled_through h.symm,
      ← Matrix.mul_assoc]
    rfl
  rw [Matrix.sub_mul,one_mul,Matrix.mul_sub,Matrix.mul_sub,mul_one,mul_one,he]
  abel

def siteSet (x y : I) (w : I) := w = x ∨ w = y

def siteDown (x y : I) (F : Op I) := F = singleDn x y ∨ F = singleDn y x ∨ F = doubleDn x y

theorem site_hit (h : x ≠ y) (hF : siteDown x y F) (hz : siteSet x y z) (p : Bool) :
    F * bit z p = 0 ∨ F * bit z p = hollow x * hollow y ∨
    siteDown x y (F * bit z p) ∨ siteDown x y (-(F * bit z p)) := by
  rcases hF with rfl|rfl|rfl
  · rcases hz with rfl|rfl <;> cases p
    · left; simp [singleDn,Matrix.mul_assoc]
    · right; left; rw [singleDn,Matrix.mul_assoc,hollow_hollow]; rfl
    · rw [single_down h,neg_neg]; exact .inr (.inr (.inr (.inr (.inr rfl))))
    · exact .inl (single_up h)
  · rcases hz with rfl|rfl <;> cases p
    · rw [single_down h.symm,doubleDn,anticomm h,neg_neg]
      exact .inr (.inr (.inl (.inr (.inr rfl))))
    · exact .inl (single_up h.symm)
    · left; simp [singleDn,Matrix.mul_assoc]
    · right; left; rw [singleDn,Matrix.mul_assoc]; rfl
  rcases hz with rfl|rfl <;> cases p
  · left; simp [doubleDn,Matrix.mul_assoc]
  · right; right; left; right; left
    rw [doubleDn,singleDn,Matrix.mul_assoc,hollow_through h]; rfl
  · exact .inl (double_down h)
  · rw [double_up h,neg_neg]; exact .inr (.inr (.inr (.inl rfl)))

end Exciton.Cold
