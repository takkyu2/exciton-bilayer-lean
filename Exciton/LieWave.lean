module

public import Exciton.LieTotal

/-! Growth of supports in the contact graph. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Circuit

open Weak Virtual
open scoped ComplexOrder ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A B C D P Q S : Mat I} {W : Matrix I J ℂ} {a b c d t : ℝ}
variable {E : Type} [Fintype E] {R V F : E → Mat I}
variable [DecidableEq E] {N : E → Finset E} {Δ : ℕ} {T : Finset E} {e : E}

structure Cover (N : E → Finset E) : Prop where
  here : ∀ i, i ∈ N i
  swap : ∀ i j, i ∈ N j → j ∈ N i

def wave (N : E → Finset E) : ℕ → Finset E → Finset E
  | 0, T => T
  | n+1, T => (wave N n T).biUnion N

omit [Fintype E] in
theorem wave_size (hd : ∀ e, (N e).card ≤ Δ) (n : ℕ) (T : Finset E) :
    (wave N n T).card ≤ T.card * Δ^n := by
  induction n with
  | zero => simp [wave]
  | succ n ih =>
    rw [wave,pow_succ,← Nat.mul_assoc]
    exact card_biUnion_le.trans ((sum_le_sum (fun i _ => hd i)).trans
      (by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ ih))

omit [Fintype E] in
theorem Cover.stays (h : Cover N) (n : ℕ) (T : Finset E) : wave N n T ⊆ wave N (n+1) T := by
  intro i hi
  rw [wave]
  exact mem_biUnion.mpr ⟨i,hi,h.here i⟩

omit [Fintype E] in
theorem Cover.includes (h : Cover N) (n : ℕ) (T : Finset E) : T ⊆ wave N n T := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih => exact ih.trans (h.stays n T)

def used (e : E) {n : ℕ} (u : Fin n → E) := insert e (univ.image u)

omit [Fintype E] in
theorem used_card (e : E) {n : ℕ} (u : Fin n → E) : (used e u).card ≤ n+1 :=
  (card_insert_le ..).trans (Nat.succ_le_succ (card_image_le.trans (by simp)))


end Circuit

end Exciton
