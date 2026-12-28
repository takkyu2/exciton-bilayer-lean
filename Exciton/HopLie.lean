module

public import Exciton.Ward

/-! The Lie algebra of one-species bilinears restricted to an arbitrary exact particle number. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Spread

open Weak
variable {X : Type} [DecidableEq X] [Fintype X] {m : ℕ} {x y z v : X}

theorem bit_anti (x y : X) (p q : Bool) :
    bit x p * bit y q + bit y q * bit x p = if x = y ∧ p ≠ q then 1 else 0 := by
  by_cases h : x = y
  · subst y
    cases p <;> cases q <;> simp
    · exact bit_unit x false
    exact bit_unit x true
  rw [bit_cross h,ite_eq_right (fun e => h e.1)]

theorem bracket_single (x y z : X) (p : Bool) :
    bracket (singleHop x y) (bit z p) =
      (if y = z ∧ p = true then bit x true else 0) -
      (if x = z ∧ p = false then bit y false else 0) := by
  have e (A B C : Mat (Finset X)) :
      bracket (A*B) C = A*(B*C+C*B)-(A*C+C*A)*B := by
    change A*B*C-C*(A*B) = _
    noncomm_ring
  rw [singleHop,e,bit_anti,bit_anti]
  cases p <;> simp [mul_ite,ite_mul]

theorem single_lie (x y u v : X) :
    singleHop x y * singleHop u v - singleHop u v * singleHop x y =
      (if y = u then singleHop x v else 0) - (if x = v then singleHop u y else 0) := by
  change bracket (singleHop x y) (bit u true * bit v false) = _
  rw [bracket_mul,bracket_single,bracket_single]
  simp [singleHop,ite_mul,mul_ite,sub_eq_add_neg]

theorem multiply_fixed (x y u v : X) (s t : Fixed X m) :
    (O m x y * O m u v) s t = (singleHop x y * singleHop u v) s.1 t.1 := by
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine sum_bij_ne_zero (fun z _ _ => z.val) (fun _ _ _ => mem_univ _)
    (fun _ _ _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ _ => rfl)
  intro z _ h
  have hz := (singleHop_preserves (left_ne_zero_of_mul h)).symm.trans s.property
  exact ⟨⟨z,hz⟩,mem_univ _,h,rfl⟩

theorem lie (m : ℕ) (x y u v : X) :
    bracket (O m x y) (O m u v) =
      (if y = u then O m x v else 0) - (if x = v then O m u y else 0) := by
  change O m x y * O m u v - O m u v * O m x y = _
  ext s t
  rw [Matrix.sub_apply,multiply_fixed,multiply_fixed,← Matrix.sub_apply,single_lie]
  split_ifs <;> rfl

theorem numbers (m : ℕ) (x y : X) : O m x x * O m y y = O m y y * O m x x := by
  rw [O_diag,O_diag,diagonal_mul_diagonal,diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

theorem number_sq (m : ℕ) (v : X) : O m v v * O m v v = O m v v := by
  rw [O_diag,diagonal_mul_diagonal]
  congr 1
  funext i
  simp

theorem commute_ne (m : ℕ) (hv : v ≠ x) (hw : v ≠ y) :
    O m v v * O m x y = O m x y * O m v v :=
  sub_eq_zero.mp (show bracket (O m v v) (O m x y) = 0 by simp [lie,hv,hw])

def takePart {I : Type} [Fintype I] (P : Mat I) : Mat I →ₗ[ℂ] Mat I where
  toFun A := P*A - P*A*P
  map_add' A B := by simp only [Matrix.mul_add,Matrix.add_mul]; abel
  map_smul' c A := by rw [Matrix.mul_smul,Matrix.smul_mul,← smul_sub]; rfl

theorem takePart_lie (m : ℕ) (v x y : X) :
    takePart (O m v v) (O m x y) =
      if v = x ∧ v ≠ y then O m x y else 0 := by
  let P := O m v v
  let A := O m x y
  have he : takePart P A = P * bracket P A := by
    change P*A-P*A*P = P*(P*A-A*P)
    rw [Matrix.mul_sub,← Matrix.mul_assoc,show P*P=P from number_sq ..,Matrix.mul_assoc]
  rw [he]
  unfold P A
  rw [lie]
  have hl : O m v v * O m v y = O m v y := by
    ext s t
    rw [multiply_fixed]
    have h : bit v false * bit v true = 1 - bit v true * bit v false :=
      eq_sub_of_add_eq (bit_unit v false)
    change (singleHop v v * singleHop v y) s.1 t.1 = singleHop v y s.1 t.1
    rw [singleHop,singleHop,← Matrix.mul_assoc,Matrix.mul_assoc _ (bit v false),
      h,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,bit_square,Matrix.zero_mul,sub_zero]
  have hr : O m v v * O m x v = 0 ∨ v = x := by
    by_cases e : v = x
    · exact Or.inr e
    left
    ext s t
    rw [O_diag,diagonal_mul,Matrix.zero_apply]
    split
    · next hv =>
      rw [one_mul]
      by_contra hn
      exact (singleHop_support hn).2.1 (mem_erase.mpr ⟨e,hv⟩)
    rw [zero_mul]
  by_cases hx : v = x
  · subst x
    by_cases hy : v = y
    · subst y; simp
    simp [hy,hl]
  simp [hx,mul_ite,hr.resolve_right hx]


end Spread

end Exciton
