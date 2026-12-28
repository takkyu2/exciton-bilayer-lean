module

public import Exciton.Positivity

/-! Thermodynamic potentials and second directional derivatives in finite volume. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped ComplexConjugate Kronecker
namespace Exciton
set_option backward.isDefEq.respectTransparency false

open Filter Topology NormedSpace
open scoped Matrix.Norms.Operator
variable {X E I : Type} [Fintype X] [DecidableEq X] [Fintype E]
variable {g : Net X E} {m : ℕ} {U β : ℝ}

@[fun_prop] theorem real_cast_smooth {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff

@[fun_prop] theorem conj_smooth {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun z : ℂ => conj z) := Complex.conjCLE.contDiff

theorem matrix_smooth [Fintype I] [DecidableEq I] {M : ℝ → Mat I}
    (h : ∀ i j, ContDiff ℝ 2 (fun s => M s i j)) : ContDiff ℝ 2 M := by
  have he : M = fun s => ∑ i, ∑ j, M s i j • (Matrix.single i j (1:ℂ) : Mat I) := by
    ext s i j
    simp [Matrix.sum_apply,Matrix.single_apply,ite_and]
  rw [he]
  fun_prop

theorem line_forward (g : Net X E) (A : E → ℝ) (b : Bool) (i j : Fock X) :
    ContDiff ℝ 2 (fun s : ℝ => forward g (s • A) b i j) := by
  simp only [forward,Matrix.sum_apply,Matrix.smul_apply,weight,Pi.smul_apply,smul_eq_mul]
  fun_prop

theorem H_smooth (g : Net X E) (m : ℕ) (U : ℝ) (A B : E → ℝ) :
    ContDiff ℝ 2 (fun s : ℝ => H g m U (s • A) (s • B)) := by
  apply matrix_smooth
  intro i j
  simp only [H,block,submatrix_apply,full,Matrix.add_apply,Matrix.neg_apply,
    Matrix.conjTranspose_apply,Complex.star_def]
  have ha := line_forward g A false (embed m i) (embed m j)
  have ha' := line_forward g A false (embed m j) (embed m i)
  have hb := line_forward g B true (embed m i) (embed m j)
  have hb' := line_forward g B true (embed m j) (embed m i)
  fun_prop

theorem exp_smooth [Fintype I] [DecidableEq I] : ContDiff ℝ 2 (exp : Mat I → Mat I) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (NormedSpace.exp_analytic (𝕂 := ℝ) (𝔸 := Mat I) x).contDiffAt

theorem Z_smooth (g : Net X E) (m : ℕ) (U β : ℝ) (A B : E → ℝ) :
    ContDiff ℝ 2 (fun s : ℝ => Z g m U β (s • A) (s • B)) := by
  have ht : ContDiff ℝ 2 (fun s : ℝ => heat g m U β (s • A) (s • B)) :=
    exp_smooth.comp ((H_smooth g m U A B).const_smul (-β))
  exact Complex.reCLM.contDiff.comp
    ((traceLinearMap (Sector X m) ℝ ℂ).toContinuousLinearMap.contDiff.comp ht)

theorem free_smooth (g : Net X E) (hm : m ≤ Fintype.card X) (U β : ℝ) (A B : E → ℝ) :
    ContDiff ℝ 2 (fun s : ℝ => free g m U β (s • A) (s • B)) := by
  exact ((Z_smooth g m U β A B).log (fun _ => (Z_pos g hm U β _ _).ne')).neg.div_const β

theorem deriv_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : Differentiable ℝ (deriv f) := by
  have h : ContDiff ℝ (1+1) f := by simpa only [one_add_one_eq_two] using hf
  exact h.deriv'.differentiable (by norm_num)

theorem second_nonneg {f : ℝ → ℝ} (hd : ContDiff ℝ 2 f)
    (hs : ∀ t, f 0 ≤ f t) : 0 ≤ deriv (deriv f) 0 := by
  have hm : IsLocalMin f 0 := Eventually.of_forall hs
  have hder : DifferentiableAt ℝ (deriv f) 0 :=
    deriv_smooth hd 0
  by_contra! hn
  have h := (hasDerivAt_iff_tendsto_slope_left_right.mp hder.hasDerivAt).2
  obtain ⟨ε,hε,hlt⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (h.eventually (gt_mem_nhds hn))
  obtain ⟨c,hc,he⟩ := exists_deriv_eq_slope f hε hd.continuous.continuousOn
    ((hd.differentiable (by norm_num)).differentiableOn)
  have hh : slope (deriv f) 0 c < 0 := hlt hc
  rw [slope_def_field,hm.deriv_eq_zero,sub_zero,sub_zero,div_lt_iff₀ hc.1,
    zero_mul,he] at hh
  exact (div_nonneg (sub_nonneg.mpr (hs _)) (sub_nonneg.mpr hε.le)).not_gt hh

theorem second_le {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (he : f 0 = g 0) (hs : ∀ t, f t ≤ g t) : deriv (deriv f) 0 ≤ deriv (deriv g) 0 := by
  have h := second_nonneg (hg.sub hf) (fun t => by
    simpa only [Pi.sub_apply,he,sub_self] using sub_nonneg.mpr (hs t))
  have de : deriv (g-f) = deriv g - deriv f := by
    ext t
    exact deriv_sub (hg.differentiable (by norm_num) t) (hf.differentiable (by norm_num) t)
  change 0 ≤ deriv (deriv (g-f)) 0 at h
  rw [de,deriv_sub (deriv_smooth hg 0) (deriv_smooth hf 0)] at h
  exact sub_nonneg.mp h

theorem curvature_le (hg : Proper g) (hm : m ≤ Fintype.card X)
    (hu : 0 ≤ U) (hb : 0 < β) (A : E → ℝ) :
    curvature g m U β A A ≤ curvature g m U β A (-A) := by
  apply second_le (free_smooth g hm U β A A) (free_smooth g hm U β A (-A))
  · simp
  · intro t
    rw [smul_neg]
    exact free_dominance hg hm hu hb _

end Exciton
