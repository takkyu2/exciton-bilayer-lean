module

public import Exciton.Model

/-! The sign of the second species is fixed by the parity of the first.
The single-string argument adapts the toggle proof in FiniteU/CAR.lean
(Kou Misaki, Apache-2.0) to arbitrary sites and complex matrices. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton

set_option backward.isDefEq.respectTransparency false
variable {X : Type} [Fintype X] [DecidableEq X] {x y : X} {s r : Finset X}

omit [Fintype X] in
@[simp] theorem flip_self (x : X) (s : Finset X) : x ∈ flipAt x s ↔ x ∉ s := by
  by_cases h : x ∈ s <;> simp [flipAt, h]

omit [Fintype X] in
theorem flip_other (h : x ≠ y) : x ∈ flipAt y s ↔ x ∈ s := by
  unfold flipAt
  split <;> simp [h]

omit [Fintype X] in
@[simp] theorem flip_twice (x : X) (s : Finset X) : flipAt x (flipAt x s) = s := by
  by_cases h : x ∈ s <;> simp [flipAt,h]

omit [Fintype X] in
theorem flip_comm (x y : X) (s : Finset X) :
    flipAt x (flipAt y s) = flipAt y (flipAt x s) := by
  by_cases h : x = y
  · rw [h]
  ext z
  by_cases hx : z = x
  · subst z; simp [flip_other h]
  by_cases hy : z = y
  · subst z; simp [flip_other hx]
  rw [flip_other hx,flip_other hy,flip_other hy,flip_other hx]

omit [DecidableEq X] in
@[simp] theorem jw_sq (x : X) (s : Finset X) : jw x s * jw x s = 1 := by
  unfold jw
  rw [← sq, ← pow_mul, mul_comm, pow_mul]
  simp

omit [DecidableEq X] in
@[simp] theorem jw_conj (x : X) (s : Finset X) : conj (jw x s) = jw x s := by simp [jw]
omit [DecidableEq X] in
@[simp] theorem jw_norm (x : X) (s : Finset X) : ‖jw x s‖ = 1 := by simp [jw]

theorem jw_insert (h : y ∉ s) (x : X) : jw x (insert y s) =
    if Fintype.equivFin X y < Fintype.equivFin X x then -jw x s else jw x s := by
  unfold jw
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (by simp [h]),pow_succ,mul_neg_one]
  · rfl

theorem jw_flip (x y : X) (s : Finset X) : jw x (flipAt y s) =
    if Fintype.equivFin X y < Fintype.equivFin X x then -jw x s else jw x s := by
  by_cases h : y ∈ s
  · have he := jw_insert (notMem_erase y s) x
    rw [insert_erase h] at he
    rw [flipAt,ite_eq_left h]
    split <;> simp_all only [ite_true,ite_false,neg_neg]
  · rw [flipAt,ite_eq_right h,jw_insert h]

@[simp] theorem jw_own (x : X) (s : Finset X) : jw x (flipAt x s) = jw x s := by
  simp [jw_flip]

theorem bit_mul_apply (x : X) (p : Bool) (M : Mat (Finset X)) (s r : Finset X) :
    (bit x p * M) s r =
      if decide (x ∈ s) = p then jw x s * M (flipAt x s) r else 0 := by
  by_cases h : decide (x ∈ s) = p <;> simp [Matrix.mul_apply,bit,h]

theorem bit_apply (x : X) (p : Bool) (s r : Finset X) :
    bit x p s r = if decide (x ∈ s) = p ∧ r = flipAt x s then jw x s else 0 := rfl

@[simp] theorem bit_adj (x : X) (p : Bool) : (bit x p)ᴴ = bit x (!p) := by
  ext s r
  rw [conjTranspose_apply,Complex.star_def,bit_apply,bit_apply]
  by_cases h : r = flipAt x s
  · subst r
    cases p <;> by_cases h : x ∈ s <;> simp [h]
  · have hh : s ≠ flipAt x r := fun he => h (by rw [he,flip_twice])
    simp [h,hh]

theorem bit_cross (h : x ≠ y) (p q : Bool) :
    bit x p * bit y q + bit y q * bit x p = 0 := by
  ext s r
  simp only [Matrix.add_apply,Matrix.zero_apply,bit_mul_apply,bit_apply,flip_other h,
    flip_other h.symm,jw_flip,flip_comm y x s,ite_and]
  rcases lt_or_gt_of_ne ((Fintype.equivFin X).injective.ne h) with he|he
  · simp only [he,not_lt_of_ge he.le,ite_true,ite_false]
    split_ifs <;> ring
  · simp only [he,not_lt_of_ge he.le,ite_true,ite_false]
    split_ifs <;> ring

@[simp] theorem bit_square (x : X) (p : Bool) : bit x p * bit x p = 0 := by
  ext s r
  cases p <;> by_cases h : x ∈ s <;> simp [bit_mul_apply,bit_apply,h]

theorem bit_number (x : X) (p : Bool) : bit x p * bit x (!p) =
    diagonal fun s => if decide (x ∈ s) = p then (1 : ℂ) else 0 := by
  ext s r
  cases p <;> by_cases h : x ∈ s <;> by_cases he : s = r <;>
    simp [bit_mul_apply,bit_apply,h,he,eq_comm (a:=r) (b:=s)]

theorem bit_unit (x : X) (p : Bool) : bit x p * bit x (!p) + bit x (!p) * bit x p = 1 := by
  rw [bit_number,show bit x (!p) * bit x p = diagonal
    (fun s => if decide (x ∈ s) = !p then (1 : ℂ) else 0) by simpa using bit_number x (!p)]
  ext s r
  by_cases h : x ∈ s <;> cases p <;> simp [diagonal_apply,h,Matrix.one_apply]

@[simp] theorem parity_adj (X : Type) [Fintype X] [DecidableEq X] : (parity X)ᴴ = parity X := by
  ext i j
  simp [parity,diagonal_apply,eq_comm]
  split <;> simp_all

@[simp] theorem parity_sq (X : Type) [Fintype X] [DecidableEq X] :
    parity X * parity X = 1 := by
  rw [parity,diagonal_mul_diagonal]
  ext s r
  simp only [diagonal_apply,Matrix.one_apply]
  rw [← sq,← pow_mul,mul_comm,pow_mul]
  simp

omit [Fintype X] in
theorem flip_parity (x : X) (s : Finset X) :
    (-1:ℂ) ^ (flipAt x s).card = -(-1) ^ s.card := by
  by_cases h : x ∈ s
  · rw [flipAt,ite_eq_left h]
    have he := card_insert_of_notMem (notMem_erase x s)
    rw [insert_erase h] at he
    rw [he,pow_succ,mul_neg_one,neg_neg]
  · rw [flipAt,ite_eq_right h,card_insert_of_notMem h,pow_succ,mul_neg_one]

theorem parity_bit (x : X) (p : Bool) : parity X * bit x p = -(bit x p * parity X) := by
  ext s r
  simp only [parity, diagonal_mul,mul_diagonal,Matrix.neg_apply,bit_apply]
  split_ifs with h
  · rw [h.2,flip_parity]; ring
  · ring

@[simp] theorem destroy_true (x : X) : destroy x true = parity X ⊗ₖ bit x true := by
  simp [destroy,create,conjTranspose_kronecker]

@[simp] theorem destroy_false (x : X) : destroy x false = bit x false ⊗ₖ 1 := by
  simp [destroy,create,conjTranspose_kronecker]

def ferm (x : X) (b p : Bool) : Mat (Fock X) :=
  if b then parity X ⊗ₖ bit x (!p) else bit x p ⊗ₖ 1

theorem ferm_car (x y : X) (b c p q : Bool) :
    ferm x b p * ferm y c q + ferm y c q * ferm x b p =
    if x = y ∧ b = c ∧ p ≠ q then 1 else 0 := by
  cases b <;> cases c <;> simp only [ferm, Bool.false_eq_true, ite_false, ite_true,
    ← mul_kronecker_mul,one_mul,mul_one,parity_sq]
  · rw [← add_kronecker]
    by_cases h : x = y
    · subst y
      have h1 : bit x true * bit x false + bit x false * bit x true = 1 := bit_unit x true
      have h2 : bit x false * bit x true + bit x true * bit x false = 1 := bit_unit x false
      cases p <;> cases q <;> simp [h1,h2]
    · simp [h,bit_cross h]
  · rw [← add_kronecker,parity_bit]
    simp
  · rw [← add_kronecker,parity_bit]
    simp
  · rw [← kronecker_add]
    by_cases h : x = y
    · subst y
      have h1 : bit x true * bit x false + bit x false * bit x true = 1 := bit_unit x true
      have h2 : bit x false * bit x true + bit x true * bit x false = 1 := bit_unit x false
      cases p <;> cases q <;> simp [h1,h2]
    · simp [h,bit_cross h]

theorem car (x y : X) (b c : Bool) :
    create x b * create y c + create y c * create x b = 0 ∧
    destroy x b * destroy y c + destroy y c * destroy x b = 0 ∧
    destroy x b * create y c + create y c * destroy x b =
      if x = y ∧ b = c then 1 else 0 := by
  have hd (z : X) (a : Bool) : destroy z a = ferm z a false := by
    cases a <;> simp [ferm]
  simp only [hd,show create = fun (z : X) a => ferm z a true from rfl,ferm_car]
  simp

end Exciton
