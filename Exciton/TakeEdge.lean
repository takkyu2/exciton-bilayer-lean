module

public import Exciton.Neighbors

/-! Retain just the desired hop in a bounded number of applications of the insertion inequality. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Spread

section
open Weak
variable {X : Type} [DecidableEq X] [Fintype X] {m : ℕ} {x y z v : X}
open Cold
variable {E : Type} [Fintype E] {g : Net X E} {U β r a b : ℝ} {d : ℕ}

theorem motion_touches (g : Net X E) (U : ℝ) (m : ℕ) (x y : X) :
    touches (fun v => O m v v) (O m x y) (bracket (drift g m U 0) (O m x y))
      (neighborhood g x y) := by
  intro v hv
  simp only [neighborhood,mem_insert,mem_union] at hv
  push Not at hv
  obtain ⟨hx,hy,hs,hd⟩ := hv
  refine ⟨commute_ne _ hx hy,?_⟩
  rw [motion_eq,Matrix.mul_sum,Matrix.sum_mul]
  refine sum_congr rfl fun e he => ?_
  have hu : v ≠ g.src e := fun h => hs (mem_image.mpr ⟨e,he,h.symm⟩)
  have hw : v ≠ g.dst e := fun h => hd (mem_image.mpr ⟨e,he,h.symm⟩)
  simp only [Matrix.mul_smul,Matrix.smul_mul,stroke,lie,Matrix.mul_add,Matrix.add_mul,
    Matrix.sub_mul,Matrix.mul_sub,mul_ite,ite_mul,Matrix.zero_mul,Matrix.mul_zero,
    commute_ne m hu hy,commute_ne m hw hy,commute_ne m hx hu,commute_ne m hx hw]

def linkWeight (g : Net X E) (v x : X) := ∑ e,
  ((if g.src e = x ∧ g.dst e = v then g.amp e else 0) +
   (if g.dst e = x ∧ g.src e = v then g.amp e else 0))

omit [Fintype X] in
theorem linkWeight_le (hw : ∀ e, 0 ≤ g.amp e) {e : E}
    (h : (g.src e = x ∧ g.dst e = v) ∨ (g.dst e = x ∧ g.src e = v)) :
    g.amp e ≤ linkWeight g v x := by
  apply le_trans _ (single_le_sum (f := fun i =>
    ((if g.src i = x ∧ g.dst i = v then g.amp i else 0) +
     (if g.dst i = x ∧ g.src i = v then g.amp i else 0)))
    (fun i _ => add_nonneg (ite_nonneg (hw _) le_rfl) (ite_nonneg (hw _) le_rfl)) (mem_univ e))
  rcases h with h|h
  · rw [ite_eq_left h]
    exact le_add_of_nonneg_right (ite_nonneg (hw _) le_rfl)
  rw [ite_eq_left h]
  exact le_add_of_nonneg_left (ite_nonneg (hw _) le_rfl)

theorem take_motion (g : Net X E) (U : ℝ) (m : ℕ) (hx : v ≠ x) (hy : v ≠ y) :
    takePart (O m v v) (bracket (drift g m U 0) (O m x y)) =
      linkWeight g v x • O m v y := by
  have he (i j : X) : takePart (O m v v) (bracket (O m i j) (O m x y)) =
      if j = x ∧ i = v then O m v y else 0 := by
    rw [lie,map_sub]
    by_cases h : i = v
    · subst i
      by_cases e : j = x <;> simp [e,hy,takePart_lie]
    split_ifs <;> simp_all [takePart_lie,Ne.symm h]
  rw [motion_eq,map_sum,linkWeight,sum_smul]
  apply sum_congr_of_eq_on_inter
  · exact fun e _ hn => (hn (mem_univ _)).elim
  · intro e _ hn
    simp only [incident,mem_filter,mem_univ,true_and] at hn
    push Not at hn
    simp [hn.1.1,hn.1.2]
  intro e _ _
  rw [← Complex.coe_smul,map_smul,Complex.coe_smul]
  simp only [stroke,map_add,he,add_smul,smul_add,ite_smul,zero_smul,smul_ite,smul_zero]

end
open Weak
open scoped ComplexOrder ComplexConjugate Kronecker
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    {K A B : Mat I} {P : J → Mat I} {U β r a b C : ℝ}
variable [Nonempty I] {W : Finset J} {n : ℕ} {t : ℝ}

def after (r U C L : ℝ) := 1 + charge r U C C * L
def moveCost (r U C : ℝ) (n : ℕ) :=
  let L := after r U C (bracketCost r U C n)
  2 * (L + after r U C L)

omit [Nonempty I] in
theorem Regular.after_pos (h : Regular K P U β r C) {L : ℝ} (hl : 0 ≤ L) : 0 < after r U C L :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (charge_pos h.start h.repulsion C C).le hl)

omit [Nonempty I] in
theorem Regular.move_pos (h : Regular K P U β r C) (n : ℕ) : 0 < moveCost r U C n := by
  have hl := h.after_pos (h.nonneg n)
  exact mul_pos (by norm_num) (add_pos hl (h.after_pos hl.le))

omit [Nonempty I] in
theorem Regular.after_step (h : Regular K P U β r C)
    {L p : ℝ} (hl : 0 ≤ L) (ht : 0 ≤ t) (hp : p^2 ≤ charge r U C C * (L * t^2)) :
    p ≤ after r U C L * t := by
  have hc := charge_pos h.start h.repulsion C C
  apply le_of_sq_le_sq _ (mul_nonneg (h.after_pos hl).le ht)
  rw [mul_pow]
  rw [← mul_assoc] at hp
  have hs : charge r U C C * L ≤ after r U C L ^ 2 := by
    unfold after
    nlinarith [mul_nonneg hc.le hl,sq_nonneg (charge r U C C * L)]
  exact hp.trans (mul_le_mul_of_nonneg_right hs (sq_nonneg _))

theorem Regular.retained (h : Regular K P U β r C) (ha : Bound A C)
    (hd : Bound (bracket K A) C) (hd' : Bound (bracket K (bracket K A)) C)
    (ht : touches P A (bracket K A) W) (hn : W.card ≤ n) (i : J)
    (hv : 0 ≤ t) (hv' : t ≤ 1) (hs : score (state K P U β) A ≤ t^16) :
    score (state K P U β) (takePart (P i) (bracket K A)) ≤ moveCost r U C n * t := by
  let R := state K P U β
  let D := bracket K A
  let M := bracketCost r U C n
  let L := after r U C M
  have hc := charge_pos h.start h.repulsion C C
  have he : score R D ≤ M * (t^2)^2 := by
    rw [← pow_mul]
    exact h.motion ha hd hd' ht hn (by positivity)
      (pow_le_one₀ hv hv') (by rw [← pow_mul]; exact hs)
  have h₁ : score R (P i * D) ≤ L*t^2 :=
    h.after_step (h.nonneg n) (sq_nonneg _)
      ((h.left hd h.norm_pos i).trans (mul_le_mul_of_nonneg_left he hc.le))
  have hl : 0 < L := h.after_pos (h.nonneg n)
  have hk : Bound (P i * D) C := by simpa using (h.norm i).mul hd
  have h₂ : score R (P i * D * P i) ≤ after r U C L * t :=
    h.after_step hl.le hv ((h.right hk h.norm_pos i).trans (mul_le_mul_of_nonneg_left h₁ hc.le))
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one hv hv' (by decide : (2:ℕ) ≠ 0)) hl.le)
  apply (h.pos.sub h.weight (P i * D) (P i * D * P i)).trans
  exact (mul_le_mul_of_nonneg_left (add_le_add h₃ h₂) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by unfold moveCost; dsimp only [L,M]; ring)


end Spread

end Exciton
