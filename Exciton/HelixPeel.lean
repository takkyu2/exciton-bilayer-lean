module

public import Exciton.HelixCost

/-! Remove one level of a real field, preserving the ordering of its distinct values. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Knots

variable {I : Type} [DecidableEq I] {F : (I → ℝ) → ℝ} {K : I → I → ℝ}

variable [Fintype I] {x y u v a b : I → ℝ} {c d : ℝ} {S : Finset I}

omit [Fintype I] [DecidableEq I] in
theorem clipping (x y t : ℝ) :
    |x-y| = |(x-min x t)-(y-min y t)| + |min x t - min y t| := by
  rcases le_total x t with hx|hx <;> rcases le_total y t with hy|hy
  · simp [min_eq_left hx,min_eq_left hy]
  · rw [min_eq_left hx,min_eq_right hy,abs_of_nonpos (by linarith : x-y ≤ 0),
      abs_of_nonpos (by linarith : x-x-(y-t) ≤ 0),abs_of_nonpos (by linarith : x-t ≤ 0)]
    ring
  · rw [min_eq_right hx,min_eq_left hy,abs_of_nonneg (by linarith : 0 ≤ x-y),
      abs_of_nonneg (by linarith : 0 ≤ x-t-(y-y)),abs_of_nonneg (by linarith : 0 ≤ t-y)]
    ring
  rw [min_eq_right hx,min_eq_right hy,sub_self t,abs_zero,add_zero,sub_sub_sub_cancel_right]

def concordant (u v : I → ℝ) := ∀ i j, u i < u j → v i ≤ v j

omit [DecidableEq I] in
theorem peel (h : concordant u v) (hh : ¬ ∀ i j, u i = u j) :
    ∃ (a b : I → ℝ) (c d : ℝ), u = a+b ∧ 0 ≤ d ∧
      (∀ i, (a i = d ∧ c ≤ v i) ∨ (a i = 0 ∧ v i ≤ c)) ∧
      (∀ i j, |u i-u j| = |a i-a j| + |b i-b j|) ∧ concordant b v ∧
      (univ.image b).card < (univ.image u).card := by
  classical
  obtain ⟨i,j,hij⟩ := (show ∃ i j, u i ≠ u j from by push Not at hh; exact hh)
  obtain ⟨k,_,hk⟩ := exists_max_image univ u ⟨i,mem_univ _⟩
  let S := univ.filter (fun i => u i < u k)
  have hs : S.Nonempty := by
    by_cases hi : u i = u k
    · exact ⟨j,mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (hk _ (mem_univ _))
        (by intro he; exact hij (hi.trans he.symm))⟩⟩
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (hk _ (mem_univ _)) hi⟩⟩
  obtain ⟨l,hl,hL⟩ := exists_max_image S u hs
  obtain ⟨m,hm,hM⟩ := exists_max_image S v hs
  have ht : u l < u k := (mem_filter.mp hl).2
  let b : I → ℝ := fun i => min (u i) (u l)
  let a := u-b
  refine ⟨a,b,v m,u k-u l,(sub_add_cancel u b).symm,(sub_pos.mpr ht).le,?_,
    fun i j => clipping (u i) (u j) (u l),?_,?_⟩
  · intro i
    rcases (hk i (mem_univ _)).eq_or_lt with h₁|h₁
    · left
      refine ⟨by simp [a,b,h₁,min_eq_right ht.le],h m i ?_⟩
      rw [h₁]
      exact (mem_filter.mp hm).2
    have hi : i ∈ S := mem_filter.mpr ⟨mem_univ _,h₁⟩
    exact Or.inr ⟨by simp [a,b,min_eq_left (hL _ hi)],hM _ hi⟩
  · intro i j h₁
    exact h i j (lt_of_not_ge (fun he => h₁.not_ge (min_le_min he le_rfl)))
  refine card_lt_card ⟨?_,?_⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    rcases le_total (u i) (u l) with hi|hi
    · exact mem_image.mpr ⟨i,mem_univ _,(min_eq_left hi).symm⟩
    exact mem_image.mpr ⟨l,mem_univ _,(min_eq_right hi).symm⟩
  intro hs
  obtain ⟨i,_,hi⟩ := mem_image.mp (hs (mem_image_of_mem u (mem_univ k)))
  exact ht.not_ge (hi.ge.trans (min_le_right (u i) (u l)))

end Knots

end Exciton
