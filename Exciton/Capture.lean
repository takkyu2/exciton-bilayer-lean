module

public import Exciton.Exchange

/-! A second local filter isolates the diagonal part of motion on a physical edge. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Spread

open Weak Cold
variable {X E : Type} [DecidableEq X] [Fintype X] [Fintype E] {m : ℕ}
    {g : Net X E} {U β r h a p : ℝ} {D : ℕ} {x y u v : X}

theorem vacant_lie (m : ℕ) (x y u v : X) :
    vacant m x y * bracket (O m u v) (O m x y) =
      if v = x ∧ u = y then vacant m x y else 0 := by
  have h₀ : vacant m x y * O m x v = 0 := by
    rw [vacant,Matrix.sub_mul,one_mul,numbers,Matrix.sub_mul,
      Matrix.mul_assoc (O m y y),left_on,sub_self]
  have h₁ : vacant m x y * O m u y = if u = y then vacant m x y else 0 := by
    rw [vacant,Matrix.mul_assoc]
    split
    · next e => rw [e,number_sq]
    next e => rw [left_off m e,mul_zero]
  rw [lie,Matrix.mul_sub,mul_ite,mul_ite,h₀,mul_zero,ite_self,sub_zero,h₁]
  split_ifs <;> simp_all

theorem diagonal_motion (g : Net X E) (U : ℝ) (m : ℕ) (x y : X) :
    vacant m x y * bracket (drift g m U 0) (O m x y) =
      linkWeight g y x • vacant m x y := by
  rw [motion_eq,Matrix.mul_sum,linkWeight,sum_smul]
  apply sum_congr_of_eq_on_inter
  · exact fun e _ hn => (hn (mem_univ _)).elim
  · intro e _ hn
    simp only [incident,mem_filter,mem_univ,true_and] at hn
    push Not at hn
    simp [hn.1.1,hn.1.2]
  intro e _ _
  simp only [Matrix.mul_smul,stroke,Matrix.mul_add,vacant_lie,add_smul,
    smul_add,ite_smul,zero_smul,smul_ite,smul_zero]

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {K A B : Mat I} {P : J → Mat I} {C : ℝ}
variable [Nonempty I] {W : Finset J} {n : ℕ} {t : ℝ}

theorem Regular.caught (s : Regular K P U β r C) (ha : Bound A C)
    (hd : Bound (bracket K A) C) (hd' : Bound (bracket K (bracket K A)) C)
    (ht : touches P A (bracket K A) W) (hn : W.card ≤ n) (i j : J)
    (hv : 0 ≤ t) (hv' : t ≤ 1) (hs : score (state K P U β) A ≤ t^16) :
    score (state K P U β) ((1 - P j) * P i * bracket K A) ≤ moveCost r U C n * t := by
  let R := state K P U β
  let D := bracket K A
  let M := bracketCost r U C n
  let L := after r U C M
  have hc := charge_pos s.start s.repulsion C C
  have he : score R D ≤ M * (t^2)^2 := by
    rw [← pow_mul]
    exact s.motion ha hd hd' ht hn (by positivity)
      (pow_le_one₀ hv hv') (by rw [← pow_mul]; exact hs)
  have h₁ : score R (P i * D) ≤ L*t^2 :=
    s.after_step (s.nonneg n) (sq_nonneg _)
      ((s.left hd s.norm_pos i).trans (mul_le_mul_of_nonneg_left he hc.le))
  have hl : 0 < L := s.after_pos (s.nonneg n)
  have hk : Bound (P i * D) C := by simpa using (s.norm i).mul hd
  have h₂ : score R (P j * (P i * D)) ≤ after r U C L * t :=
    s.after_step hl.le hv ((s.left hk s.norm_pos j).trans (mul_le_mul_of_nonneg_left h₁ hc.le))
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one hv hv' (by decide : (2:ℕ) ≠ 0)) hl.le)
  rw [Matrix.mul_assoc,Matrix.sub_mul,one_mul]
  apply (s.pos.sub s.weight (P i * D) (P j * (P i * D))).trans
  exact (mul_le_mul_of_nonneg_left (add_le_add h₃ h₂) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by unfold moveCost; dsimp only [L,M]; ring)


end Spread

end Exciton
