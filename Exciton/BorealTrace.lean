module

public import Exciton.BorealSize
public import Exciton.BorealSaw

/-! Transverse variation of the cutoff and the bound for one coordinate slice. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas
set_option backward.isDefEq.respectTransparency false

open Torus Glaze
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s h m n : ℕ} {A : ι → ℝ} {u v : Point N → ℝ}


theorem turn (t : ℝ) (x y : ℝ) :
    t * |x^2-y^2| ≤ t^2*(x-y)^2+x^2+y^2 := by
  rcases le_total 0 (x^2-y^2) with h|h
  · rw [abs_of_nonneg h]
    linarith only [sq_nonneg x,sq_nonneg y,sq_nonneg (t*(x-y)-x),sq_nonneg (t*(x-y)-y)]
  rw [abs_of_nonpos h]
  linarith only [sq_nonneg x,sq_nonneg y,sq_nonneg (t*(x-y)+x),sq_nonneg (t*(x-y)+y)]

theorem vary (v : Point N → ℝ) (r : ℕ) (i : ι) :
    r * variation v i ≤ (r:ℝ)^2*(∑ x, fd v i x ^ 2) + 2 * (∑ x, (v x)^2) := by
  have he := sum_le_sum (s:=univ) fun x _ =>
    turn r (v (x+Torus.unit N i)) (v x)
  rw [sum_add_distrib,sum_add_distrib,sum_move (N:=N) i (fun x => (v x)^2),
    ← mul_sum,← mul_sum,add_assoc,← two_mul] at he
  exact he

theorem Harm.vary (q : Harm A o r u) (hc : Coeff A) (i : ι) (hr : 0 < r) :
    variation (localize o r u) i ≤ 300000002 * r * mass o r u := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < r by positivity)
  refine (Boreas.vary _ r i).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (q.diff hc i) (sq_nonneg (r:ℝ)),localized_le o r u]

theorem Harm.slice (q : Harm A o r u) (hc : Coeff A) (i : ι) (hr : 0 < r)
    (hr' : r ≤ N i) (z : ZMod (N i)) :
    Boreas.slice (localize o r u) i z ≤ 300000003 * r * mass o r u := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < N i by exact_mod_cast NeZero.pos (N i))
  refine (slice_le _ _ _).trans ?_
  have he : (r:ℝ) ≤ N i := by exact_mod_cast hr'
  linarith only [localized_le o r u,mul_le_mul_of_nonneg_right he
    (mul_nonneg (Nat.cast_nonneg r) (mass_nn o r u)),
    mul_le_mul_of_nonneg_left (q.vary hc i hr) (Nat.cast_nonneg (N i))]

end Exciton.Boreas
