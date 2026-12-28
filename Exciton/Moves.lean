module

public import Exciton.Selection

/-! Exact selection rules in the relative occupation strings. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Orbital

variable {X : Type} [Fintype X] [DecidableEq X]

variable {d : Pairing X} {A B : Mat (Space X)} {q r : Q}

def Moves (d : Pairing X) (A : Mat (Space X)) (q : Q) :=
  ∀ s t, A s t ≠ 0 → qsum d s = qsum d t + q

omit [Fintype X] [DecidableEq X] in
theorem Moves.add (h : Moves d A q) (k : Moves d B q) : Moves d (A+B) q := by
  intro s t hn
  by_cases h₁ : A s t = 0
  · exact k s t (fun h₂ => hn (by simp [h₁,h₂]))
  exact h s t h₁

omit [Fintype X] [DecidableEq X] in
theorem Moves.neg (h : Moves d A q) : Moves d (-A) q :=
  fun s t hn => h s t (fun he => hn (by simp [he]))

omit [Fintype X] [DecidableEq X] in
theorem Moves.sub (h : Moves d A q) (k : Moves d B q) : Moves d (A-B) q := by
  rw [sub_eq_add_neg]; exact h.add k.neg

omit [Fintype X] [DecidableEq X] in
theorem Moves.smul (h : Moves d A q) (z : ℂ) : Moves d (z • A) q :=
  fun s t hn => h s t (fun he => hn (by simp [he]))

omit [Fintype X] [DecidableEq X] in
theorem Moves.real (h : Moves d A q) (z : ℝ) : Moves d (z • A) q := by
  rw [← Complex.coe_smul]
  exact h.smul _

omit [Fintype X] [DecidableEq X] in
theorem Moves.sum {I : Type} (S : Finset I) {f : I → Mat (Space X)}
    (h : ∀ i ∈ S, Moves d (f i) q) : Moves d (∑ i ∈ S, f i) q := by
  intro s t hn
  contrapose! hn
  rw [Matrix.sum_apply]
  exact sum_eq_zero fun i hi => by_contra fun he => hn (h i hi s t he)

omit [Fintype X] in
theorem Moves.diag (f : Space X → ℂ) : Moves d (diagonal f) 0 := by
  intro s t hn
  by_cases he : s = t
  · rw [he,add_zero]
  simp [he] at hn

omit [Fintype X] in
theorem Moves.one : Moves d 1 0 := by rw [← diagonal_one]; exact Moves.diag _

omit [DecidableEq X] in
theorem Moves.mul (h : Moves d A q) (k : Moves d B r) : Moves d (A*B) (q+r) := by
  intro s t hn
  rw [Matrix.mul_apply] at hn
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hi
  rw [h _ _ h₁,k _ _ h₂]
  abel

omit [DecidableEq X] in
theorem Moves.mul0 (h : Moves d A 0) (k : Moves d B 0) : Moves d (A*B) 0 := by
  simpa using h.mul k

theorem Moves.comm (h : Moves d A 0) (q : Q) : Commute A (select d q) := by
  rw [Commute,SemiconjBy,select]
  ext s t
  rw [diagonal_mul,mul_diagonal]
  by_cases he : A s t = 0
  · simp [he]
  simp [h _ _ he]

theorem bit_moves (d : Pairing X) (u : Mode X) (p : Bool) :
    Moves d (bit u p) (if p then ch d u else -ch d u) := by
  intro s t hn
  rw [bit_apply] at hn
  split at hn
  · next h =>
    obtain ⟨rfl,rfl⟩ := h
    by_cases hs : u ∈ s
    · simp only [hs,decide_true,ite_true,flipAt,qsum]
      rw [← add_sum_erase _ _ hs,add_comm]
    simp only [hs,decide_false,Bool.false_eq_true,ite_false,flipAt,qsum,sum_insert hs]
    abel
  contradiction

theorem raw_moves (d : Pairing X) (x : X) (b p : Bool) :
    Moves d (raw d x b p) (if p then tag b else -tag b) := by
  have hh := bit_moves d (x,b) (if d.high x then p else !p)
  cases p <;> cases h : d.high x <;> simpa [raw,ch,h] using hh

theorem field_moves (d : Pairing X) (x : X) (b p : Bool) :
    Moves d (field d x b p) (if p then tag b else -tag b) := by
  unfold field
  split
  · exact raw_moves d _ b p
  split
  · exact ((raw_moves d _ b p).sub (raw_moves d _ b p)).smul _
  exact ((raw_moves d _ b p).add (raw_moves d _ b p)).smul _

theorem step_moves (d : Pairing X) (x y : X) (b : Bool) : Moves d (step d x y b) 0 := by
  simpa [step] using (field_moves d x b true).mul (field_moves d y b false)

end Orbital
end Exciton
