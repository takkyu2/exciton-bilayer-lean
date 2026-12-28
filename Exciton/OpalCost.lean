module

public import Exciton.OpalChange

/-! Control the derivative of a translated density by weighted curvature. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {r h : E → ℝ} {b : E → E} {l m : List E}

variable {φ : (E → ℝ) → ℝ} {U V T : E → ℂ} {q q' : ℂ}
open scoped ComplexConjugate

variable {P : E → ℂ} {α β γ ε τ η κ δ : ℝ}

variable {m₀ n₀ j₀ : ℕ} {l₀ : List E}

theorem Jet.change_mvt (j : Jet f g H D)
    (he : ∀ x y, ‖W (H x y)‖ ≤ (1/12000)*‖W y‖) (hw : DualBound W w K)
    (hk : 0 ≤ K) (x y : E) :
    |dot y (g x-g (x+w))| ≤ K*(1/12000)*‖W y‖ := by
  classical
  let F (t : ℝ) := dot y (g (x+t • w))
  have h (t : ℝ) : HasDerivAt F (dot w (H (x+t • w) y)) t := by
    rw [j.symm]
    exact (innerSL ℝ y).hasFDerivAt.comp_hasDerivAt t (j.slope x w t)
  obtain ⟨t,_,ht⟩ := exists_hasDerivAt_eq_slope F _ zero_lt_one
    (continuous_iff_continuousAt.mpr (fun t => (h t).continuousAt)).continuousOn
    (fun t _ => h t)
  simp only [F,one_smul,zero_smul,add_zero,sub_zero,div_one] at ht
  rw [map_sub,abs_sub_comm,← ht,mul_assoc]
  exact (hw _).trans (mul_le_mul_of_nonneg_left (he _ _) hk)

theorem Lit.change (e : Lit W f) (hw : DualBound W w (10*α)) (ha : 0 < α) :
    Gentle W (changeOf f w) α (1/1200) := by
  obtain ⟨g,H,D,j,_,hg,he⟩ := e.start
  refine ⟨⟨_,j.change_trace hg w,fun y x => ?_⟩,by norm_num,by norm_num,fun x => (change_pos ..).le⟩
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (change_pos ..)]
  have ht := j.change_mvt he hw (by positivity) x y
  linarith only [mul_le_mul_of_nonneg_left ht (change_pos f w x).le]

end Exciton.Glaze
