module

public import Exciton.FlakeLaw

/-! The two derivatives of a finite mixture, with its covariance subtracted. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory Filter Topology
variable {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {a w : E}
    {s t K D : ℝ} {p : ℝ → ℝ}

variable {I : Type} [Fintype I] {U : I → E → ℝ} {G : I → E → E}
    {J : I → E → E →ₗ[ℝ] E} {ρ : I → ℝ} {q : I → E}


theorem rangeH_apply (U : I → E → ℝ) (G : I → E → E) (J : I → E → E →ₗ[ℝ] E) (x y : E) :
    rangeH U G J x y = ∑ i, (freq U x i • J i x y +
      (freq U x i * (dot y (sway U G x) - dot y (G i x))) • G i x) := by
  rw [rangeH,LinearMap.sub_apply,avgH_apply,penalty_apply,sum_add_distrib,sub_sub_eq_add_sub,
    add_sub_assoc]
  congr 1
  rw [sway]
  generalize dot y (bias (freq U x) (fun i => G i x)) = r
  rw [bias,smul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_comm r,← smul_sub,← sub_smul,smul_smul]

variable [Nonempty I]

theorem sway_deriv (h : ∀ i, Jet (U i) (G i) (J i) D) (x y : E) (s : ℝ) :
    HasDerivAt (fun t : ℝ => sway U G (x+t • y)) (rangeH U G J (x+s • y) y) s := by
  rw [rangeH_apply]
  exact HasDerivAt.fun_sum fun i _ => (freq_deriv h x y s i).fun_smul ((h i).slope x y s)

theorem freq_cont (h : ∀ i, Jet (U i) (G i) (J i) D) (x y : E) (i : I) :
    Continuous (fun t : ℝ => freq U (x+t • y) i) :=
  continuous_iff_continuousAt.mpr fun s => (freq_deriv h x y s i).continuousAt

theorem sway_cont (h : ∀ i, Jet (U i) (G i) (J i) D) (x y : E) :
    Continuous (fun t : ℝ => sway U G (x+t • y)) :=
  continuous_iff_continuousAt.mpr fun s => (sway_deriv h x y s).continuousAt

theorem avgH_bound (h : ∀ i, Jet (U i) (G i) (J i) D) (x y : E) :
    ‖averageH U J x y‖ ≤ D * ‖y‖ := by
  rw [avgH_apply]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (g:=fun i => freq U x i * (D * ‖y‖)) fun i _ => ?_).trans ?_)
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (freq_pos ..)]
    exact mul_le_mul_of_nonneg_left ((h i).bound x y) (freq_pos ..).le
  rw [← sum_mul,freq_sum,one_mul]

theorem rangeH_cont [FiniteDimensional ℝ E]
    (h : ∀ i, Jet (U i) (G i) (J i) D) (x y w : E) :
    Continuous (fun t : ℝ => rangeH U G J (x+t • y) w) := by
  simp only [rangeH_apply]
  have hd := (dot w).continuous_of_finiteDimensional
  refine continuous_finsetSum _ fun i _ => ?_
  have hc := freq_cont h x y i
  have hg := (h i).grad_cont x y
  exact (hc.smul ((h i).cont x y w)).add
    ((hc.mul ((hd.comp (sway_cont h x y)).sub (hd.comp hg))).smul hg)

theorem fee_jet [FiniteDimensional ℝ E] (h : ∀ i, Jet (U i) (G i) (J i) D)
    (hu : 0 ≤ u) (hc : ∀ x y, ‖penalty (freq U x) (fun i => G i x) y‖ ≤ u * ‖y‖) :
    Jet (fee U) (sway U G) (rangeH U G J) (D + u) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨fee_deriv h,sway_deriv h,rangeH_cont h,fun x y w => rangeH_symm h x w y,
    add_nonneg (h i).nn hu,
    fun x y => ?_⟩
  rw [rangeH,LinearMap.sub_apply,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (avgH_bound h x y) (hc x y))


end Exciton.Glaze
