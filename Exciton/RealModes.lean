module

public import Exciton.TwoSources

/-! Reflection in the real axis, real Fourier coefficients, and signed activities. -/

@[expose] public section
noncomputable section
open Finset Filter Topology Real
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Complex
open scoped ComplexOrder ComplexConjugate

variable {J : Type} [Fintype J] {q : J → Q} {p : J → ℂ} {z : Source}
    {β M R r : ℝ} {b s : Bool} {x y : ℂ}

theorem real_series_conj (hp : ∀ i, conj (p i) = p i) (b : Bool) (x y : ℂ) :
    series q p (axes b (conj x) (conj y)) = conj (series q p (axes b x y)) := by
  simp [series,couple_axes,map_sum,hp,← Complex.exp_conj]

theorem Tube.real_p (h : Tube q p β M) (i : J) : conj (p i) = p i :=
  Complex.conj_eq_iff_im.mpr (Complex.pos_iff.mp (h.coeff i)).2.symm

theorem Tube.mean_conj (h : Tube q p β M) (b : Bool) (x y : ℂ) :
    mean q p b (axes b (conj x) (conj y)) = conj (mean q p b (axes b x y)) := by
  have hp (i : J) : conj (p i * component q b i) = p i * component q b i := by
    simp [component,h.real_p]
  rw [mean,mean,total,total,real_series_conj hp,real_series_conj h.real_p,map_div₀]

theorem Tube.real_mean (h : Tube q p β M) (b : Bool) (u v : ℝ) :
    (((mean q p b (axes b u v)).re):ℂ) = mean q p b (axes b u v) :=
  Complex.conj_eq_iff_re.mp (by simpa using (h.mean_conj b u v).symm)

theorem harmonic_turn (q : J → Q) (p : J → ℂ) (b : Bool) (n : ℤ) :
    Function.Periodic (fun t : ℝ => cexp (-↑n * (↑t*I)) *
      mean q p b (axes b (posLine 0 t) 0)) turn := by
  intro t
  have h := periodic_axis q p b b 0 (posLine 0 t)
  have he : posLine 0 (t+turn) = posLine 0 t + ↑turn*I := by
    simp only [posLine,ofReal_add,add_mul,add_assoc]
  dsimp only at h ⊢
  rw [he,h,ofReal_add,add_mul,mul_add,Complex.exp_add,← Int.cast_neg,exp_turn,mul_one]

theorem Tube.real_harmonic (h : Tube q p β M) (b : Bool) (n : ℤ) :
    ((harmonic q p b n).re:ℂ) = harmonic q p b n := by
  let g := fun t : ℝ => cexp (-↑n * (↑t*I)) * mean q p b (axes b (posLine 0 t) 0)
  have ht (t : ℝ) : g (turn-t) = conj (g t) := by
    rw [sub_eq_neg_add,(show Function.Periodic g turn from harmonic_turn q p b n) (-t)]
    have he : posLine 0 (-t) = conj (posLine 0 t) := by simp [posLine]
    have hc := h.mean_conj b (posLine 0 t) 0
    rw [map_zero] at hc
    simp [g,he,hc,← Complex.exp_conj]
  have he : conj (∫ t in (0:ℝ)..turn, g t) = ∫ t in (0:ℝ)..turn, g t := by
    have h₁ : (∫ t in (0:ℝ)..turn, conj (g t)) = conj (∫ t in (0:ℝ)..turn, g t) := by
      simp only [intervalIntegral,integral_conj,map_sub]
    rw [← h₁]
    simp_rw [← ht]
    rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]
  apply Complex.conj_eq_iff_re.mp
  change conj ((1/turn:ℝ) • ∫ t in (0:ℝ)..turn, g t) = (1/turn:ℝ) • ∫ t in (0:ℝ)..turn, g t
  rw [Complex.real_smul,map_mul,conj_ofReal,he]

def activity (q : J → Q) (p : J → ℂ) (b s : Bool) : ℝ :=
  direction s * (harmonic q p b (if s then 1 else -1)).re

def lead (q : J → Q) (p : J → ℂ) (b : Bool) (x : ℂ) :=
  (activity q p b true:ℂ) * cexp x - (activity q p b false:ℂ) * cexp (-x)

def residual (q : J → Q) (p : J → ℂ) (b : Bool) (z : Source) :=
  mean q p b z - lead q p b (z b)

def tiny (β M : ℝ) := 36*M*Real.exp (β/8-99*β/100)^2

theorem Tube.minor (h : Tube q p β M) (hb : 2000 ≤ β)
    (hx : |x.re| ≤ β/8) (hy : |y.re| ≤ β/8) (b : Bool) :
    ‖residual q p b (axes b x y)‖ ≤ tiny β M := by
  simp only [residual,lead,axes_self,activity,direction,ite_true,Bool.false_eq_true,
    ite_false,one_mul,ofReal_neg,h.real_harmonic,neg_mul,sub_neg_eq_add]
  exact h.approx (by linarith) hx hy b

theorem Tube.activity_le (h : Tube q p β M) (hb : 0 ≤ β) (b s : Bool) :
    |activity q p b s| ≤ M * Real.exp (-(99*β/100)) := by
  rw [activity,abs_mul,abs_direction,one_mul]
  apply (Complex.abs_re_le_norm _).trans
  cases s
  · exact (h.harmonic_le hb b).2
  exact (h.harmonic_le hb b).1

end Exciton.Cold
