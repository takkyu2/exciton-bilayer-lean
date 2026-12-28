module

public import Exciton.BeaconModes

/-! Sum nonnegative correlations when only one microscopic pair per ordered cell pair is prescribed. -/

@[expose] public section
noncomputable section
open Finset Matrix
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {P N : ι → ℕ}
    [∀ i, NeZero (P i)] [∀ i, NeZero (N i)]


variable {X T : Type} [Fintype X] [Fintype T] {a : ℝ}

theorem off_diagonal_sum (f : X → X → ℝ) (hV : 2 ≤ Fintype.card X)
    (ha : 0 ≤ a) (hf : ∀ i j, 0 ≤ f i j) (h : ∀ i j, i ≠ j → a ≤ f i j) :
    a/2 * (Fintype.card X:ℝ)^2 ≤ ∑ x, ∑ y, f x y := by
  classical
  have hh (i : X) : ((Fintype.card X:ℝ)-1) * a ≤ ∑ j, f i j := by
    rw [sub_mul,one_mul,sub_le_iff_le_add]
    calc
      _ = ∑ _ : X, a := by simp
      _ ≤ ∑ j, (f i j + if i = j then a else 0) := by
        refine sum_le_sum fun j _ => ?_
        split
        · exact le_add_of_nonneg_left (hf i j)
        next hn => simpa using h i j hn
      _ = _ := by simp [sum_add_distrib]
  have hv : 2 ≤ (Fintype.card X:ℝ) := by exact_mod_cast hV
  refine le_trans ?_ (sum_le_sum (s:=univ) (fun i _ => hh i))
  rw [sum_const,card_univ,nsmul_eq_mul]
  have hv' : (Fintype.card X:ℝ)/2 ≤ Fintype.card X - 1 := by linarith
  exact le_trans (by apply le_of_eq; ring)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv' ha) (Nat.cast_nonneg _))

theorem off_cell_sum [DecidableEq T] (p : X → T) (f : X → X → ℝ)
    (hV : 2 ≤ Fintype.card T) (ha : 0 ≤ a) (hf : ∀ i j, 0 ≤ f i j)
    (h : ∀ i j, i ≠ j → ∃ x y, p x = i ∧ p y = j ∧ a ≤ f x y) :
    a/2 * (Fintype.card T:ℝ)^2 ≤ ∑ x, ∑ y, f x y := by
  let F (i j : T) := ∑ x ∈ univ.filter (fun x => p x = i),
    ∑ y ∈ univ.filter (fun y => p y = j), f x y
  have hF (i j) : 0 ≤ F i j :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => hf _ _
  have he (i j : T) (hne : i ≠ j) : a ≤ F i j := by
    obtain ⟨x,y,hx,hy,hl⟩ := h i j hne
    refine le_trans ?_ (single_le_sum (f:=fun x =>
      ∑ y ∈ univ.filter (fun y => p y = j), f x y)
      (fun _ _ => sum_nonneg fun _ _ => hf _ _)
      (show x ∈ univ.filter (fun x => p x = i) by simp [hx]))
    exact hl.trans (single_le_sum (f:=f x) (fun i _ => hf x i)
      (show y ∈ univ.filter (fun y => p y = j) by simp [hy]))
  refine (off_diagonal_sum F hV ha hF he).trans_eq ?_
  unfold F
  rw [← sum_fiberwise univ p (fun x => ∑ y, f x y)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_fiberwise _ _ _

end Torus


end Exciton
