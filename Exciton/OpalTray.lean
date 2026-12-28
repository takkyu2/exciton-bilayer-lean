module

public import Exciton.OpalTriangle
public import Exciton.OpalDiff

/-! Complex expectation along an orthogonal family and its derivative. -/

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

variable [FiniteDimensional ℝ E]

structure Tray (l : List E) (f : E → ℝ) (g : E → E) (H : E → E →ₗ[ℝ] E) (D : ℝ) :
    Prop where
  frame : Frame l
  jet : Jet f g H D
  small : D ≤ 1/16
  grad : Quiet g

def glint (l : List E) (f : E → ℝ) (U : E → ℂ) (x : E) := tint (survey l f x) U

def scent (g : E → E) (y x : E) := (dot y (g x):ℂ)

variable (e : Tray l f g H D)
include e

theorem Tray.mean (x : E) : Mean (survey l f x) :=
  ((e.frame.ready e.jet e.small).survey (e.jet.enlarge (by linarith only [e.jet.nn]))).1 x

theorem Tray.column (hr : Traced r b) : ∃ b', Traced (examine l f r) b' := by
  obtain ⟨_,_,_,_,_,hc⟩ := e.frame.column e.jet e.small e.grad
  obtain ⟨b',hb',_⟩ := hc _ _ hr
  exact ⟨b',hb'⟩

theorem Tray.toned (hu : Toned U) : Toned (glint l f U) := by
  obtain ⟨⟨_,hr⟩,_,hi⟩ := hu
  exact ⟨e.column hr,e.column hi⟩

theorem Tray.scent (y : E) : Traced (fun x => dot y (g x)) (fun x => H x y) := by
  have h := e.jet.nn
  refine ⟨e.grad.test y,⟨fun x z => e.jet.cont x z y,D*‖y‖,by positivity,fun x =>
    e.jet.bound x y⟩,?_⟩
  intro x z s
  rw [e.jet.symm]
  exact ((dot y).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (e.jet.slope x z s))

theorem Tray.report (hu : Toned U) (y x : E) :
    pulse (glint l f U) y x = tint (survey l f x) (pulse U y) -
      (tint (survey l f x) (fun z => U z * Glaze.scent g y z) -
        tint (survey l f x) U * tint (survey l f x) (Glaze.scent g y)) := by
  obtain ⟨⟨_,hr⟩,_,hi⟩ := hu
  have h := ((e.frame.report e.jet e.small e.grad hr y x 0).ofReal_comp.fun_add
    ((e.frame.report e.jet e.small e.grad hi y x 0).ofReal_comp.mul_const Complex.I)).deriv
  simp only [zero_smul,add_zero] at h
  have he : (fun t : ℝ => glint l f U (x+t • y)) =
      fun t : ℝ => ((examine l f (fun z => (U z).re) (x+t • y)):ℂ) +
        (examine l f (fun z => (U z).im) (x+t • y):ℂ)*Complex.I :=
    funext fun _ => (Complex.re_add_im _).symm
  rw [pulse,he,h,funext (pulse_eq hr hi y)]
  unfold Glaze.scent
  rw [(e.mean x).tint_real]
  apply Complex.ext <;> simp [tint]

end Exciton.Glaze
