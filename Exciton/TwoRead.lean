module

public import Exciton.ReadOut

/-! Local observations in two distinct islands keep the Jordan-Wigner string of the later one. -/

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

variable {δ θ : ℝ} {N : Major X Y} {s : X ⊕ Y → Z}
variable {V W S T : View X Z} {A : Mat (Fock X)} {B : Mat (Fock Z)}
variable {K K' : Change X Y Z} {D : Mat (Fock Y)}

def TwoRead (p : X → Z) (q : Y → Z) (K : Change X Y Z) :=
  ∀ i b, Through K (orders X Y i b) (bit (Sum.elim p q i) b)

theorem two_read {V : View (X ⊕ Y) Z} (hn : Reorder N) (hv : Reads (Sum.elim p q) V) :
    TwoRead p q (N * V) := by
  intro i b
  apply in_order _ (hv _ _)
  cases b
  · exact hn.down _
  exact hn.up _

def later (K : Change X Y Z) (s : Finset X) : View Y Z := Matrix.of fun i j => K (s,i) j

omit [Fintype Z] [DecidableEq Z] [DecidableEq Y] in
theorem later_parity (K : Change X Y Z) (s : Finset X) (H : Mat (Finset Y)) :
    later ((parity X ⊗ₖ H) * K) s = ((-1:ℂ)^s.card) • (H * later K s) := by
  ext i j
  simp [later,parity,Matrix.mul_apply,Fintype.sum_prod_type,diagonal_apply,ite_mul,
    Finset.mul_sum,mul_assoc]

theorem move_sign (b : Bool) (y : Y) (n : ℕ) :
    bit y b * (parity Y)^n = ((-1:ℂ)^n) • ((parity Y)^n * bit y b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,← Matrix.mul_assoc,ih,Matrix.smul_mul,Matrix.mul_assoc,
      show bit y b * parity Y = -(parity Y * bit y b) by rw [parity_bit,neg_neg],
      Matrix.mul_neg,← Matrix.mul_assoc,pow_succ,mul_smul,neg_one_smul]

namespace TwoRead
variable (h : TwoRead p q K)
include h

theorem early (s : Finset Y) : Reads p (takeRow K s) := by
  intro x b
  have ht := h (.inl x) b
  have hh : Through K (bit x b ⊗ₖ (1:Mat (Finset Y))) (bit (p x) b) := by
    cases b <;> simpa only [orders,fields,Sum.elim_inl,conjTranspose_kronecker,conjTranspose_one,
      Bool.false_eq_true,ite_false,ite_true,bit_adj,Bool.not_true] using ht
  rw [Through,← row_left,hh,row_right]

theorem late (s : Finset X) : Reads q ((parity Y)^s.card * later K s) := by
  intro y b
  have ht := h (.inr y) b
  have hh : Through K (parity X ⊗ₖ bit y b) (bit (q y) b) := by
    cases b <;> simpa only [orders,fields,Sum.elim_inr,conjTranspose_kronecker,parity_adj,
      Bool.false_eq_true,ite_false,ite_true,bit_adj,Bool.not_true] using ht
  rw [Through,← Matrix.mul_assoc,move_sign,Matrix.smul_mul,Matrix.mul_assoc,← Matrix.mul_smul,
    ← later_parity,hh,Matrix.mul_assoc]
  rfl

end TwoRead


end Embed

end Exciton
