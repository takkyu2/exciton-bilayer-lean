module

public import Exciton.ArcApprox

/-! Sum over the difference angle only after each separate contour has been returned to the same line. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped ComplexConjugate
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace Glide

open Filter Topology Metric Set
variable {f g h j : ℂ → ℂ} {m n k : ℕ} {c ε r x y u a b δ R M : ℝ} {z w : ℂ}

open MeasureTheory

variable {J : Type} [Fintype J] [Nonempty J] {F G : J → ℂ → ℂ}
open scoped ComplexOrder

def averageArc (G : J → ℂ → ℂ) (R : ℝ) :=
  ∑ j, arc (G j) (Real.pi*R) 0

theorem together (hf : ∀ i, Shape (F i) M δ R) (h₀ : ∀ i, 0 < F i 0)
    (hn : 128*(1+Real.pi*R) ≤ δ*M) :
    ∃ C : ℝ, 0 < C ∧ ∀ G : J → ℂ → ℂ,
      (∀ i, Close (F i) (G i) M δ R) → (∀ i, Differentiable ℂ (G i)) →
      ‖averageArc G R - C‖ ≤ 2053*δ*C := by
  choose C hC h using fun i => (hf i).arc_approx (Complex.pos_iff.mp (h₀ i)).1
    (Complex.pos_iff.mp (h₀ i)).2.symm hn
  refine ⟨∑ i, C i,sum_pos (fun _ _ => hC _) univ_nonempty,fun G hg hd => ?_⟩
  rw [averageArc,Complex.ofReal_sum,← sum_sub_distrib,mul_sum]
  exact (norm_sum_le ..).trans (sum_le_sum fun i _ => h i _ (hg i) (hd i))

theorem arc_compare (hf : ∀ i, Shape (F i) M δ R) (h₀ : ∀ i, 0 < F i 0)
    (hn : 128*(1+Real.pi*R) ≤ δ*M) :
    0 < (averageArc F R).re ∧ ∀ G : J → ℂ → ℂ,
      (∀ i, Close (F i) (G i) M δ R) → (∀ i, Differentiable ℂ (G i)) →
      ‖averageArc G R / averageArc F R - 1‖ ≤ 8212*δ := by
  obtain ⟨C,hC,h⟩ := together hf h₀ hn
  have h₁ := h F (fun i => (hf i).self) (fun i => (hf i).smooth)
  obtain ⟨i⟩ := ‹Nonempty J›
  have hd := (hf i).accuracy
  have h₂ := (Complex.re_le_norm _).trans ((norm_neg _).le.trans h₁)
  rw [neg_sub,Complex.sub_re,Complex.ofReal_re] at h₂
  have hl : C/2 ≤ (averageArc F R).re := by nlinarith [(hf i).small]
  have hp : 0 < (averageArc F R).re := by linarith
  have hb := hl.trans (Complex.re_le_norm _)
  refine ⟨hp,fun G hg ht => ?_⟩
  have hne := norm_pos_iff.mp (hp.trans_le (Complex.re_le_norm _))
  rw [div_sub_one hne,norm_div,div_le_iff₀ (norm_pos_iff.mpr hne)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (C:ℂ) _).trans ?_
  rw [norm_sub_rev (C:ℂ)]
  linarith [h G hg ht,mul_le_mul_of_nonneg_left hb hd.le]

end Glide

end Exciton
