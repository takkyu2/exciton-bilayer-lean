module

public import Exciton.OpalMean

/-! A complex line derivative represented by a pair of bounded real gradients. -/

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

def Toned (U : E → ℂ) :=
  (∃ b, Traced (fun x => (U x).re) b) ∧ ∃ b, Traced (fun x => (U x).im) b

def pulse (U : E → ℂ) (y x : E) := deriv (fun s : ℝ => U (x+s • y)) 0

theorem Toned.quiet (hu : Toned U) : Quiet U :=
  Quiet.pair (Classical.choose_spec hu.1).val (Classical.choose_spec hu.2).val

theorem pulse_eq {b' : E → E} (hr : Traced (fun x => (U x).re) b)
    (hi : Traced (fun x => (U x).im) b') (y x : E) :
    pulse U y x = (dot y (b x):ℂ) + (dot y (b' x):ℂ)*Complex.I := by
  have he := ((hr.slope x y 0).ofReal_comp.fun_add
    ((hi.slope x y 0).ofReal_comp.mul_const Complex.I)).deriv
  simpa only [pulse,Complex.re_add_im,zero_smul,add_zero] using! he

theorem Toned.slope (hu : Toned U) (x y : E) (s : ℝ) :
    HasDerivAt (fun t : ℝ => U (x+t • y)) (pulse U y (x+s • y)) s := by
  obtain ⟨⟨b,hr⟩,b',hi⟩ := hu
  rw [pulse_eq hr hi]
  simpa only [Complex.re_add_im] using
    (hr.slope x y s).ofReal_comp.fun_add ((hi.slope x y s).ofReal_comp.mul_const Complex.I)

theorem Toned.deriv (hu : Toned U) (y : E) : Quiet (pulse U y) := by
  obtain ⟨⟨b,hr⟩,b',hi⟩ := hu
  simp only [funext (pulse_eq hr hi y)]
  exact (hr.grad.test y).complex.plus ((hi.grad.test y).complex.product (Quiet.solid _))

theorem Traced.plus {b' : E → E} (hr : Traced r b) (hh : Traced h b') :
    Traced (fun x => r x+h x) (fun x => b x+b' x) := by
  refine ⟨hr.val.plus hh.val,hr.grad.plus hh.grad,fun x y s => ?_⟩
  rw [map_add]; exact (hr.slope x y s).add (hh.slope x y s)

theorem Traced.minus {b' : E → E} (hr : Traced r b) (hh : Traced h b') :
    Traced (fun x => r x-h x) (fun x => b x-b' x) := by
  refine ⟨hr.val.minus hh.val,hr.grad.minus hh.grad,fun x y s => ?_⟩
  rw [map_sub]; exact (hr.slope x y s).sub (hh.slope x y s)

theorem Traced.scale (hr : Traced r b) (t : ℝ) :
    Traced (fun x => t*r x) (fun x => t • b x) := by
  refine ⟨(Quiet.fixed _).prod hr.val,(Quiet.fixed _).times hr.grad,fun x y s => ?_⟩
  rw [map_smul,smul_eq_mul]; exact (hr.slope x y s).const_mul _

end Exciton.Glaze
