module

public import Exciton.RidgeRates

/-! At most one center near any point, with a uniform bound for the remaining sum. -/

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

variable {I : Type} [Fintype I] {c : I → Point N} {π₀ : Point N → Point N}
    {Y₀ : Set (Point N)} {j₀ i₀ : I}

open Real
variable {c₀ : Point N} {f : Point N → ℝ} {G : ℕ → Finset (Point N)}


def share (n : ℕ) (y x : Point N) := exp (64-rangeD n y x)

theorem near_count (h : Separated c n) (x : Point N) :
    (univ.filter (fun i => 4*distance (c i) x < gap n)).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro i hi j hj
  by_contra hn
  have ht := (h _ _ hn).trans (tri _ x _)
  rw [rev x] at ht
  have := (mem_filter.mp hi).2
  have := (mem_filter.mp hj).2
  omega

theorem share_sum (h : Separated c n) (hd : Fintype.card ι ≤ 3) (x : Point N) :
    ∑ i, share n (c i) x ≤ exp 64 + 1 := by
  have ht (i : I) : share n (c i) x ≤ (if 4*distance (c i) x < gap n then exp 64 else 0) +
      decay (distance x (c i))/32 := by
    split
    · exact le_add_of_le_of_nonneg (exp_le_exp.mpr (sub_le_self _ (range_nn ..)))
        (by have := decay_pos (distance x (c i)); positivity)
    next he =>
      rw [zero_add,rev x]
      refine le_trans ?_ (decay_tail (le_of_not_gt he))
      rw [share,exp_le_exp]
      linarith only [range_nn n (c i) x,Nat.cast_nonneg (α:=ℝ) n]
  refine (sum_le_sum (s:=univ) (fun i _ => ht i)).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,← sum_div]
  exact add_le_add (mul_le_of_le_one_left (exp_pos _).le (by exact_mod_cast near_count h x))
    (by linarith only [decay_sum h.inj x hd])

omit [DecidableEq ι] [∀ i, NeZero (N i)] in
theorem share_one (h : Coat n o u) (hv : ∀ x, 0 < v x) (hs : Slow n o v) (x : Point N) :
    (v o)^2 * (u x)^2 ≤ share n o x * (v x)^2 := by
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (mul_nonneg (hv _).le (h.pos _).le)
    (mul_le_mul (hs x).1 (h.hi _) (h.pos _).le (by have := hv x; positivity)) 2).trans ?_
  rw [mul_right_comm,← exp_add,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [share,sq,← exp_add,exp_le_exp]
  linarith only [range_nn n o x]

end Exciton.Boreas
