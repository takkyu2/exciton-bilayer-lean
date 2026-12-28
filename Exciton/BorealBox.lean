module

public import Exciton.Metric
public import Exciton.GlazeGraph

/-! Local quadratic mass and translations on the discrete torus. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas
set_option backward.isDefEq.respectTransparency false

open Torus Glaze
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s h m n : ℕ} {A : ι → ℝ} {u v : Point N → ℝ}


def ball (o : Point N) (r : ℕ) := univ.filter (fun x => distance o x ≤ r)

def mass (o : Point N) (r : ℕ) (u : Point N → ℝ) := ∑ x ∈ ball o r, (u x)^2

theorem mem_ball : x ∈ ball o r ↔ distance o x ≤ r := by simp [ball]

theorem ball_inc (o : Point N) (h : r ≤ s) : ball o r ⊆ ball o s :=
  fun _ hx => mem_ball.mpr ((mem_ball.mp hx).trans h)

theorem mass_nn (o : Point N) (r : ℕ) (u : Point N → ℝ) : 0 ≤ mass o r u :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem mass_inc (o : Point N) (h : r ≤ s) (u : Point N → ℝ) : mass o r u ≤ mass o s u :=
  sum_le_sum_of_subset_of_nonneg (ball_inc o h) fun _ _ _ => sq_nonneg _

theorem mass_le (o : Point N) (r : ℕ) (u : Point N → ℝ) : mass o r u ≤ ∑ x, (u x)^2 :=
  sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _

theorem sum_move {M : Type} [AddCommMonoid M] (i : ι) (f : Point N → M) :
    ∑ x, f (x + Torus.unit N i) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight _) f

theorem sum_shift {M : Type} [AddCommMonoid M] (a : Point N) (f g : Point N → M)
    (h : ∀ x, f x = g (x+a)) : ∑ x, f x = ∑ x, g x := by
  simp_rw [h]
  exact Equiv.sum_comp (Equiv.addRight a) g

theorem along (o x : Point N) (i : ι) :
    distance o (x + Torus.unit N i) ≤ distance o x + 1 ∧
    distance o x ≤ distance o (x + Torus.unit N i) + 1 := distance_step o x i

theorem back (o x : Point N) (i : ι) :
    distance o (x - Torus.unit N i) ≤ distance o x + 1 ∧
    distance o x ≤ distance o (x - Torus.unit N i) + 1 := by
  simpa only [sub_add_cancel] using (along o (x-Torus.unit N i) i).symm

theorem tri (x y z : Point N) : distance x z ≤ distance x y + distance y z := by
  simpa only [distance_same,zero_add] using
    ((Spread.shortest (fun _ => 0) x y).join (Spread.shortest _ y z)).lip
      (distance x) (fun e => distance_step x e.1 e.2)

theorem rev (x y : Point N) : distance x y = distance y x := by
  have aux (a b : Point N) : distance a b ≤ distance b a := by
    simpa only [distance_same,zero_add] using (Spread.shortest (fun _ => 0) b a).rev.lip
      (distance a) (fun e => distance_step a e.1 e.2)
  exact le_antisymm (aux _ _) (aux _ _)

end Exciton.Boreas
