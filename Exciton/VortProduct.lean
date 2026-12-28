module

public import Exciton.VortChart

/-! The iterated integral along a list is an ordinary finite-dimensional integral. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Boreas.Vortex
set_option backward.isDefEq.respectTransparency false

open Torus
variable {ι : Type} [DecidableEq ι] [Fintype ι] {N : ι → ℕ} [∀ i, NeZero (N i)]
    {o x y z : Point N} {i j : ι} {r s m n t l : ℕ} {X Y Z : Finset (Point N)}

open Glaze MeasureTheory Filter Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {l w : List E}
    {v : E} {f : E → ℝ} {g : E → E} {H : E → E →ₗ[ℝ] E} {D : ℝ}


variable [MeasurableSpace E] [BorelSpace E]

theorem pool_product (h : Admits l f) (hf : Measurable f) (hn : ∀ p, 0 ≤ f p) (p : E) :
    Integrable (fun t => f (p+chart l t)) ∧
    (∫ t, f (p+chart l t)) = pool l f p := by
  induction l generalizing f with
  | nil =>
    have : IsEmpty (Fin ([] : List E).length) := ⟨fun i => Fin.elim0 i⟩
    have he : (MeasureTheory.volume : Measure (Fin ([] : List E).length → ℝ)) = Measure.dirac 0 :=
      Measure.pi_of_empty _ _
    rw [he]
    simp [pool]
  | cons a l ih =>
    rw [Admits] at h
    let g (x : E) := ∫ r : ℝ, f (x+r • a)
    have hg : Measurable g := by
      refine (StronglyMeasurable.integral_prod_right (f:=fun (x : E) (r : ℝ) =>
        f (x+r • a)) ?_).measurable
      exact (hf.comp (show Continuous (fun z : E × ℝ => z.1+z.2 • a) by fun_prop).measurable).stronglyMeasurable
    obtain ⟨h₁,h₂⟩ := ih h.2 hg (fun x => integral_nonneg fun _ => hn _)
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (0 : Fin (l.length+1))).symm
    have hm : MeasurePreserving e MeasureTheory.volume MeasureTheory.volume :=
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) (0 : Fin (l.length+1))).symm _
    let F (z : ℝ × (Fin l.length → ℝ)) := f (p+chart l z.2+z.1 • a)
    have he : (fun t => f (p+chart (a::l) t)) ∘ e = F := by
      funext z
      simp only [Function.comp_apply,e,chart_cons,F]
      congr 1; abel
    have hF : Measurable F :=
      hf.comp (show Continuous (fun z : ℝ × (Fin l.length → ℝ) => p+chart l z.2+z.1 • a)
        from (continuous_const.add ((chart_cont l).comp continuous_snd)).add
          (continuous_fst.smul continuous_const)).measurable
    have hi : Integrable F (MeasureTheory.volume.prod MeasureTheory.volume) := by
      refine (integrable_prod_iff' hF.aestronglyMeasurable).mpr ⟨Eventually.of_forall fun t =>
        h.1 (p+chart l t),?_⟩
      simp only [F,Real.norm_eq_abs,abs_of_nonneg (hn _)]
      exact h₁
    constructor
    · rw [← hm.integrable_comp_emb e.measurableEmbedding,he]
      exact hi
    erw [← hm.integral_comp']
    change (∫ z, ((fun t => f (p+chart (a::l) t)) ∘ e) z) = _
    rw [he]
    erw [integral_prod_symm F hi]
    exact h₂

end Exciton.Boreas.Vortex
