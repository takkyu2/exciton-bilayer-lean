module

public import Exciton.OpalTrace

/-! Products by a scalar and pointwise differences of complex readings. -/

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

theorem Toned.mul (hu : Toned U) (q : ℂ) : Toned (fun x => q*U x) := by
  obtain ⟨⟨_,hr⟩,_,hi⟩ := hu
  simp only [Toned,Complex.mul_re,Complex.mul_im]
  exact ⟨⟨_,(hr.scale q.re).minus (hi.scale q.im)⟩,_,(hi.scale q.re).plus (hr.scale q.im)⟩

theorem Toned.sub (hu : Toned U) (hv : Toned V) : Toned (fun x => U x-V x) := by
  obtain ⟨⟨_,hr⟩,_,hi⟩ := hu
  obtain ⟨⟨_,hs⟩,_,ht⟩ := hv
  exact ⟨⟨_,hr.minus hs⟩,_,hi.minus ht⟩

theorem Toned.pulse_mul (hu : Toned U) (q : ℂ) (y x : E) :
    pulse (fun z => q*U z) y x = q*pulse U y x := by
  simpa only [pulse,zero_smul,add_zero] using! ((hu.slope x y 0).const_mul q).deriv

theorem Toned.pulse_sub (hu : Toned U) (hv : Toned V) (y x : E) :
    pulse (fun z => U z-V z) y x = pulse U y x-pulse V y x := by
  simpa only [pulse,zero_smul,add_zero] using! ((hu.slope x y 0).sub (hv.slope x y 0)).deriv

theorem Traced.complex (hr : Traced r b) : Toned (fun x => (r x:ℂ)) := by
  refine ⟨⟨_,hr⟩,fun _ => 0,Quiet.fixed 0,⟨fun _ _ => continuous_const,0,le_rfl,by simp⟩,?_⟩
  intro x y s
  simpa using hasDerivAt_const s (0:ℝ)

theorem Traced.pulse_complex (hr : Traced r b) (y x : E) :
    pulse (fun z => (r z:ℂ)) y x = (dot y (b x):ℂ) := by
  simpa only [pulse,zero_smul,add_zero] using! (hr.slope x y 0).ofReal_comp.deriv

end Exciton.Glaze
