module

public import Exciton.RealWeight

/-! Mixed-difference estimates with no smallness requirement on β times the absolute hopping. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Weak
set_option backward.isDefEq.respectTransparency false

open Expansion
open scoped ComplexConjugate Kronecker
variable {X E Y : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    {g : Net X E} {Ω I T : Finset E} {m d n C Δ : ℕ} {U β b t x : ℝ} {A B : E → ℝ}
    {a : X → Y} {z : ℂ} {y : E → ℂ} {f f' : E → ℝ}

open NormedSpace
theorem Flexible.zero_disk (hg : Proper g) (hm : m ≤ Fintype.card X)
    (h : Flexible g Ω m U β (radius C) (cost C)) (A B : E → ℝ)
    (hI : I ⊆ Ω) (hy : ∀ i ∈ I, ‖y i‖ ≤ radius C) (hx : ∀ i ∉ I, y i = mask T i) :
    (exp (symmPart (active Ω (matrix g m U β A B 0) (bond g m β A B 0) y))).trace.re ≤
      Real.exp (I.card + (Ω \ (I ∪ T)).card * cost C) * Z g m U β 0 0 := by
  rw [real_active hg]
  let S := I ∪ (Ω \ (I ∪ T))
  have hf (i) (_ : i ∈ Ω) : |(y i).re| ≤ radius C := by
    apply (Complex.abs_re_le_norm _).trans
    by_cases hi : i ∈ I
    · exact hy i hi
    rw [hx _ hi]
    exact mask_le ..
  have hh (i) (hi : i ∈ Ω) (hn : i ∉ S) : (y i).re = 1 := by
    have hi' : i ∉ I := fun he => hn (mem_union_left _ he)
    have ht : i ∈ T := by
      by_contra ht
      exact hn (mem_union_right _ (mem_sdiff.mpr ⟨hi,by simp [hi',ht]⟩))
    simp [hx i hi',mask,ht]
  refine (h.many (radius_gt _).le hf (union_subset hI sdiff_subset) hh).trans
    (mul_le_mul_of_nonneg_right ?_ (Z_pos _ hm ..).le)
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  have he : (S.card:ℝ) ≤ I.card + (↑(Ω \ (I ∪ T)).card:ℝ) := by
    exact_mod_cast card_union_le I (Ω \ (I ∪ T))
  have hc : cost C ≤ 1 := by unfold cost; rw [div_le_iff₀ (by positivity)]; simp
  exact (mul_le_mul_of_nonneg_right he (cost_pos C).le).trans
    (by rw [add_mul]; gcongr; exact mul_le_of_le_one_right (by positivity) hc)

theorem trace_switch {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {M W L : Mat J} {l : ℝ} (hw : Bound (W-M) 1) (hl : Bound L l) (hp : 0 ≤ l) :
    ‖(exp W * L).trace‖ ≤ l * (Real.exp 1 * (exp (symmPart M)).trace.re) := by
  have he : symmPart W = symmPart M + symmPart (W-M) := by
    simp only [symmPart,conjTranspose_sub,smul_sub]
    module
  have ha (Y : Mat J) : (symmPart Y).IsHermitian := by simp [IsHermitian,symmPart,add_comm]
  have hh : Bound (symmPart (W-M)) 1 := by
    apply ((hw.real (1/2)).add (hw.adj.real (1/2))).mono
    norm_num
  refine (insertion hl hp _).trans (mul_le_mul_of_nonneg_left ?_ hp)
  rw [he]
  exact pressure_cost (ha _) (ha _) hh

end Exciton.Weak
