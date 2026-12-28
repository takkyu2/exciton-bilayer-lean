module

public import Exciton.Tail
public import Exciton.Winding

/-! The two leading Fourier modes of each number derivative. The effect of the other source carries a second exponential factor. -/

@[expose] public section
noncomputable section
open Finset Filter Topology Real
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Complex
open scoped ComplexOrder ComplexConjugate

variable {J : Type} [Fintype J] {q : J → Q} {p : J → ℂ} {z : Source}
    {β M R r : ℝ} {b s : Bool} {x y : ℂ}

structure Tube (q : J → Q) (p : J → ℂ) (β M : ℝ) : Prop where
  pos : 0 < M
  coeff : ∀ i, 0 < p i
  entire : ∀ z, Strip β z → series q p z ≠ 0
  bound : ∀ z, Strip β z → ∀ b, ‖mean q p b z‖ ≤ M
  center : ∀ y : ℂ, |y.re| ≤ 99*β/100 → ∀ b,
    cyl (fun x => mean q p b (axes b x y)) 0 0 = 0

theorem diff_axis {a : Bool} (h : series q p (axes a x y) ≠ 0) (b : Bool) :
    DifferentiableAt ℂ (fun w => mean q p b (axes a w y)) x :=
  (series_deriv q (fun i => p i * component q b i) a x y).differentiableAt.div
    (series_deriv q p a x y).differentiableAt h

theorem periodic_axis (q : J → Q) (p : J → ℂ) (b a : Bool) (y : ℂ) :
    Function.Periodic (fun x => mean q p b (axes a x y)) (↑turn * I) :=
  (periodic_series q (fun i => p i * component q b i) a y).div (periodic_series q p a y)

theorem Tube.band (h : Tube q p β M) (hy : |y.re| ≤ 99*β/100) (b : Bool) :
    Band (fun x => mean q p b (axes b x y)) (99*β/100) M where
  periodic := periodic_axis _ _ _ _ _
  diff _ hx := diff_axis (h.entire _ (strip_axes _ hx hy)) _
  bound _ hx := h.bound _ (strip_axes _ hx hy) _

theorem Tube.small (h : Tube q p β M) (hr : r+1 ≤ 99*β/100)
    (hx : |x.re| ≤ r) (hy : |y.re| ≤ 99*β/100) (b : Bool) :
    ‖mean q p b (axes b x y)‖ ≤ 4*M*Real.exp (r-99*β/100) := by
  simpa only [h.center y hy b,sub_zero] using (h.band hy b).central hx hr

theorem Tube.side (h : Tube q p β M) (hr : r+1 ≤ 99*β/100)
    (hx : |x.re| ≤ r) (b : Bool) :
    Band (fun y => mean q p b (axes b x y)) (99*β/100) (4*M*Real.exp (r-99*β/100)) where
  periodic := by
    simp_rw [axes_rev b x]
    exact periodic_axis _ _ _ _ _
  diff y hy := by
    simp_rw [axes_rev b x]
    exact diff_axis (h.entire _ (strip_axes _ hy (by linarith))) _
  bound _ hy := h.small hr hx hy b

def harmonic (q : J → Q) (p : J → ℂ) (b : Bool) (n : ℤ) :=
  cyl (fun x => mean q p b (axes b x 0)) 0 n

theorem Tube.harmonic_le (h : Tube q p β M) (hb : 0 ≤ β) (b : Bool) :
    ‖harmonic q p b 1‖ ≤ M * Real.exp (-(99*β/100)) ∧
    ‖harmonic q p b (-1)‖ ≤ M * Real.exp (-(99*β/100)) := by
  have hz : |(0:ℂ).re| ≤ 99*β/100 := by simp; linarith
  simpa [harmonic] using (h.band hz b).geometric (x := 0) (r := 0)
    (by simp) (by positivity) 1

def firstPair (a c : ℂ) (x : ℂ) := a * cexp x + c * cexp (-x)

theorem Tube.approx (h : Tube q p β M) (hr : r+1 ≤ 99*β/100)
    (hx : |x.re| ≤ r) (hy : |y.re| ≤ r) (b : Bool) :
    ‖mean q p b (axes b x y) - firstPair (harmonic q p b 1) (harmonic q p b (-1)) x‖ ≤
      36*M*Real.exp (r-99*β/100)^2 := by
  have h₀ : |(0:ℂ).re| ≤ r := by simp; linarith [abs_nonneg x.re]
  have hz : |(0:ℂ).re| ≤ 99*β/100 := by linarith
  let f := fun t => mean q p b (axes b x t)
  let L := firstPair (harmonic q p b 1) (harmonic q p b (-1)) x
  have ha := (h.side hr hx b).central hy hr
  have hc := (h.side hr hx b).central h₀ hr
  have he : ‖f 0 - L‖ ≤ 4*M*Real.exp (r-99*β/100)^2 :=
    (h.band hz b).first hx hr (h.center 0 hz b)
  have ht := dist_triangle (f y) (cyl f 0 0) (f 0)
  rw [dist_comm (cyl f 0 0) (f 0)] at ht
  have hk := dist_triangle (f y) (f 0) L
  simp only [dist_eq_norm,f,L] at ht hk he
  linarith

end Exciton.Cold
