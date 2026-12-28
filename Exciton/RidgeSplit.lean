module

public import Exciton.BorealWeight
public import Exciton.BorealChain

/-! A field supported outside a ball has a harmonic gradient projection on the interior. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas
set_option backward.isDefEq.respectTransparency false

open Torus Glaze
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s h m n : ℕ} {A : ι → ℝ} {u v : Point N → ℝ}

variable {p q w : Wind N} {k : Slot ι} {S T : Finset (Point N)}
    {X Y Z : Wind N →ₗ[ℝ] Wind N} {l b : List (Wind N)}

variable {F : ℕ → Finset (Point N)} {α β γ : ℝ} {a : ι}


omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem part_plus (S : Finset (Point N)) (p q : Wind N) :
    part S (p+q) ≤ 2 * part S p + 2 * part S q := by
  simp only [part,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  simp only [sizeAt,mul_sum,← sum_add_distrib,col_add]
  exact sum_le_sum fun k _ => by linarith only [sq_nonneg (col p k x-col q k x)]

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem part_minus (S : Finset (Point N)) (p q : Wind N) :
    part S (p-q) ≤ 2 * part S p + 2 * part S q := by
  simp only [part,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  simp only [sizeAt,mul_sum,← sum_add_distrib,col_sub]
  exact sum_le_sum fun k _ => by linarith only [sq_nonneg (col p k x+col q k x)]

def Off (S : Finset (Point N)) (p : Wind N) := ∀ x ∈ S, ∀ k, col p k x = 0

omit [∀ i, NeZero (N i)] [DecidableEq ι] in
theorem off_cut (S : Finset (Point N)) (p : Wind N) : Off S (p-trim S p) := by
  intro x hx k
  rw [col_sub,col_trim,ite_eq_left hx,sub_self]

theorem Off.div (h : Off (ball o (r+1)) p) (A : ι → ℝ) (hx : x ∈ ball o r) :
    divg A p x = 0 := by
  apply sum_eq_zero
  intro i _
  have hy := mem_ball.mpr ((back o x i).1.trans (Nat.succ_le_succ (mem_ball.mp hx)))
  rw [bd,mainCol,h _ hy,h _ (ball_inc o (Nat.le_succ r) hx),sub_zero,mul_zero]

theorem remote (hq : Patch A S l) (hp : Off (ball o (r+1)) p) (hb : ball o r ⊆ S) :
    Calm A (ball o r) (cov l p) := by
  intro x hx
  exact ⟨cov_zone hq _ _ x hx,(out_div hq p _ (hb hx)).trans (hp.div _ hx)⟩

end Exciton.Boreas
