module

public import Exciton.Padlock

/-! The zero winding of each number derivative is invariant under independent chemical tilts. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Filter Topology Orbital Weak
open scoped ComplexOrder ComplexConjugate
variable {J : Type} [Fintype J] {q : J → Q} {p : J → ℂ} {z : Source}
    {β M R r : ℝ} {b s : Bool} {x y : ℂ} {u : Tilt}

def reweight (q : J → Q) (p : J → ℂ) (u : Tilt) (j : J) :=
  Complex.exp (couple (atReal u) (q j)) * p j

theorem reweight_series (q : J → Q) (p : J → ℂ) (u : Tilt) (z : Source) :
    series q (reweight q p u) z = series q p (atReal u + z) := by
  unfold series reweight
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_assoc,← Complex.exp_add]
  congr 2
  simp only [couple,Pi.add_apply]
  ring

theorem reweight_mean (q : J → Q) (p : J → ℂ) (u : Tilt) (b : Bool) (z : Source) :
    mean q (reweight q p u) b z = mean q p b (atReal u + z) := by
  have ht : (fun i => reweight q p u i * component q b i) =
      reweight q (fun i => p i * component q b i) u := by
    funext j; simp only [reweight,mul_assoc]
  rw [mean,mean,total,total,ht,reweight_series,reweight_series]

theorem reweight_center (q : J → Q) (p : J → ℂ) (u : Tilt) (b : Bool) (y : ℂ) :
    cyl (fun x => mean q (reweight q p u) b (axes b x y)) 0 0 =
    cyl (fun x => mean q p b (axes b x (u (!b) + y))) (u b) 0 := by
  have ht (t : ℝ) : atReal u + axes b (posLine 0 t) y =
      axes b (posLine (u b) t) (u (!b) + y) := by
    funext a
    cases b <;> cases a <;> simp [axes,atReal,posLine]
  unfold cyl
  simp_rw [reweight_mean,ht]

theorem Stable.translate (h : Stable q p β M) (hb : 2000 ≤ β/100)
    (hu : ∀ b, |u b| ≤ 98*β/100) : Stable q (reweight q p u) (β/100) M := by
  have add {a : Bool} {z : ℂ} (hz : |z.re| ≤ 99*(β/100)/100) :
      |((u a:ℂ) + z).re| ≤ 99*β/100 := by
    rw [Complex.add_re,Complex.ofReal_re]
    exact (abs_add_le ..).trans (by linarith [hu a])
  have hz (z : Source) (ht : Strip (β/100) z) : Strip β (atReal u + z) :=
    fun a => add (ht a)
  refine ⟨hb,fun z ht => ?_,fun z ht b => ?_,fun y hy b => ?_⟩
  · rw [reweight_series]; exact h.entire _ (hz z ht)
  · rw [reweight_mean]; exact h.bound _ (hz z ht) b
  have he := add (a := !b) hy
  have hf : Band (fun x => mean q p b (axes b x (u (!b)+y))) (99*β/100) M :=
    ⟨periodic_axis _ _ _ _ _,fun _ hx => diff_axis (h.entire _ (strip_axes b hx he)) b,
      fun _ hx => h.bound _ (strip_axes b hx he) b⟩
  rw [reweight_center,hf.cyl_move (by linarith [hu b]) (y := 0) (by rw [abs_zero]; linarith),
    h.center _ he b,mul_zero]

theorem reweight_selected (q : J → Q) (p : J → ℂ) (u : Tilt) :
    selected q (reweight q p u) = selected q p := by
  refine sum_congr rfl fun i hi => ?_
  simp [reweight,(mem_filter.mp hi).2]

end Exciton.Cold
