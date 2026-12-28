module

public import Exciton.RidgeCount

/-! Summation over injective centers with an explicit volume-independent constant. -/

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


theorem decay_pos (r : ℕ) : 0 < decay r := by unfold decay; positivity

omit [DecidableEq ι] [∀ i, NeZero (N i)] [Fintype I] in
theorem Separated.inj (h : Separated c n) : Function.Injective c := by
  intro i j he
  by_contra hij
  have hh := h _ _ hij
  rw [he,distance_same] at hh
  exact (gap_pos n).not_ge hh

theorem decay_sum (hi : Function.Injective c) (o : Point N) (hd : Fintype.card ι ≤ 3) :
    ∑ i, decay (distance o (c i)) ≤ 16 := by
  let d (i : I) := distance o (c i)
  let r := univ.sup d + 1
  have he : ∀ i ∈ univ, d i ∈ range r := fun i hi => mem_range.mpr
    (Nat.lt_succ_of_le (le_sup (f:=d) hi))
  change ∑ i, decay (d i) ≤ _
  rw [← sum_fiberwise_of_maps_to he]
  refine le_trans ?_ (sum_decay r)
  apply sum_le_sum
  intro k _
  let s := univ.filter fun i => d i = k
  have hs : s.image c ⊆ ball o k := by
    intro x hx
    obtain ⟨i,hj,rfl⟩ := mem_image.mp hx
    exact mem_ball.mpr (mem_filter.mp hj).2.le
  have hc := (card_le_card hs).trans (volume o k hd)
  rw [card_image_of_injective _ hi] at hc
  refine le_trans (sum_le_card_nsmul _ _ (decay k) (fun i hi => ?_)) ?_
  · rw [(mem_filter.mp hi).2]
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (decay_pos _).le

end Exciton.Boreas
