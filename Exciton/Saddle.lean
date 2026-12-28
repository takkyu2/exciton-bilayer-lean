module

public import Exciton.Signs

/-! The positive generating function has an interior minimum over the smaller real square. Both mean charges vanish there. -/

@[expose] public section
noncomputable section
open Finset Filter Topology Real
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Complex
open scoped ComplexOrder ComplexConjugate

variable {J : Type} [Fintype J] {q : J → Q} {p : J → ℂ} {z : Source}
    {β M R r : ℝ} {b s : Bool} {x y : ℂ}

abbrev Tilt := Bool → ℝ

def atReal (u : Tilt) : Source := fun b => ↑(u b)

structure Saddle (q : J → Q) (p : J → ℂ) (β : ℝ) (u : Tilt) : Prop where
  inner : ∀ b, |u b| ≤ β/10
  balanced : ∀ b, mean q p b (atReal u) = 0

theorem atReal_axes (u : Tilt) (b : Bool) :
    axes b ↑(u b) ↑(u (!b)) = atReal u := axes_eq (atReal u) b

theorem derivative_min {f : ℝ → ℝ} {a r v c : ℝ}
    (hr : 0 < r) (hv : 0 < v) (ha : |a| ≤ r)
    (hm : IsMinOn f (Set.Icc (-r) r) a) (hd : HasDerivAt f (c*v) a)
    (hb : ∀ s, a = direction s * r → 0 < direction s * c) : c = 0 := by
  have ht : 0-a ∈ posTangentConeAt (Set.Icc (-r) r) a :=
    sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc _ _).segment_subset
      (abs_le.mp ha) ⟨by linarith,hr.le⟩)
  have he := hm.isLocalMinOn.hasFDerivWithinAt_nonneg hd.hasFDerivAt.hasFDerivWithinAt ht
  change 0 ≤ (0-a) * (c*v) at he
  have hi : |a| < r := by
    by_contra! h
    have heq := le_antisymm ha h
    have hs : ∃ s, a = direction s * r := by
      rcases le_total 0 a with h|h
      · exact ⟨true,by simpa [direction,abs_of_nonneg h] using heq⟩
      refine ⟨false,?_⟩
      simp only [direction,Bool.false_eq_true,ite_false,neg_one_mul]
      rw [abs_of_nonpos h] at heq
      linarith
    obtain ⟨s,hs⟩ := hs
    have hp := mul_pos (mul_pos hr (hb s hs)) hv
    rw [hs] at he
    linarith
  exact (mul_eq_zero.mp ((hm.isLocalMin (Icc_mem_nhds (abs_lt.mp hi).1 (abs_lt.mp hi).2)).hasDerivAt_eq_zero hd)).resolve_right hv.ne'

variable [Nonempty J]

theorem Tube.line_deriv (h : Tube q p β M) (b : Bool) (u v : ℝ) :
    let z := axes b u v
    HasDerivAt (fun t : ℝ => (series q p (axes b t v)).re)
      ((mean q p b z).re * ‖series q p z‖) u := by
  dsimp only
  have ht := (series_deriv q p b u v).real_of_complex
  have hz := series_positive h.coeff q b u v
  have he : total q p b (axes b u v) =
      mean q p b (axes b u v) * ↑‖series q p (axes b u v)‖ := by
    rw [← positive_eq_norm hz,mean,div_mul_cancel₀ _ hz.ne']
  rw [he,Complex.mul_re,ofReal_im,ofReal_re,mul_zero,sub_zero] at ht
  exact ht

theorem Window.stationary (h : Window q p β M) (b : Bool) {u v : ℝ}
    (hu : |u| ≤ β/10) (hv : |v| ≤ β/10)
    (hm : IsMinOn (fun t : ℝ => (series q p (axes b t v)).re)
      (Set.Icc (-(β/10)) (β/10)) u) :
    mean q p b (axes b u v) = 0 := by
  have hp := norm_pos_iff.mpr (series_positive h.coeff q b u v).ne'
  have he := derivative_min (by linarith [h.beta]) hp hu hm (h.line_deriv b u v)
    (fun s hs => by rw [hs]; exact h.outward b s hv)
  rw [← h.real_mean,he,ofReal_zero]

theorem Window.saddle (h : Window q p β M) : ∃ u : Tilt, Saddle q p β u := by
  let l : Tilt := fun _ => -(β/10)
  let r : Tilt := fun _ => β/10
  let F (u : Tilt) := (series q p (atReal u)).re
  have hi : (0:Tilt) ∈ Set.Icc l r := by
    constructor <;> intro a <;> simp [l,r] <;> linarith [h.beta]
  have hc : Continuous F := by unfold F series couple atReal; fun_prop
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMinOn ⟨0,hi⟩ hc.continuousOn
  have hs (b) : |u b| ≤ β/10 := abs_le.mpr ⟨hu.1 b,hu.2 b⟩
  refine ⟨u,hs,fun b => ?_⟩
  rw [← atReal_axes u b]
  apply h.stationary b (hs b) (hs (!b))
  intro t ht
  let v : Tilt := fun a => if a = b then t else u (!b)
  have he : atReal v = axes b t ↑(u (!b)) := by
    funext a
    by_cases ha : a = b <;> simp [atReal,v,axes,ha]
  have hv : v ∈ Set.Icc l r := by
    have hw (a) : |v a| ≤ β/10 := by
      unfold v
      split
      · exact abs_le.mpr ht
      exact hs _
    exact ⟨fun a => (abs_le.mp (hw a)).1,fun a => (abs_le.mp (hw a)).2⟩
  change (series q p (axes b ↑(u b) ↑(u (!b)))).re ≤ (series q p (axes b ↑t ↑(u (!b)))).re
  rw [atReal_axes,← he]
  exact hm hv

end Exciton.Cold
