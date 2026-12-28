module

public import Exciton.OpalTotal

/-! Translations and products of bounded observations with bounded gradient. -/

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

variable {P : E → ℂ} {α β γ ε τ η κ δ : ℝ}

variable {m₀ n₀ j₀ : ℕ} {l₀ : List E}

theorem Quiet.translate {F : Type} [NormedAddCommGroup F] {J : E → F} (hj : Quiet J) (w : E) :
    Quiet (fun x => J (x+w)) := by
  obtain ⟨M,hm,hb⟩ := hj.limit
  refine ⟨fun x y => ?_,M,hm,fun _ => hb _⟩
  simpa only [add_right_comm x w] using hj.cont (x+w) y

theorem Traced.translate (hr : Traced r b) (w : E) :
    Traced (fun x => r (x+w)) (fun x => b (x+w)) := by
  refine ⟨hr.val.translate w,hr.grad.translate w,fun x y s => ?_⟩
  simpa only [add_right_comm x w] using hr.slope (x+w) y s

theorem Toned.translate (hu : Toned U) (w : E) : Toned (fun x => U (x+w)) := by
  obtain ⟨⟨_,hr⟩,_,hi⟩ := hu
  exact ⟨⟨_,hr.translate w⟩,_,hi.translate w⟩

theorem pulse_translate (U : E → ℂ) (w y x : E) :
    pulse (fun z => U (z+w)) y x = pulse U y (x+w) := by
  simp only [pulse,add_right_comm x w]

theorem Traced.prod {b' : E → E} (hr : Traced r b) (hh : Traced h b') :
    Traced (fun x => r x*h x) (fun x => h x • b x+r x • b' x) := by
  refine ⟨hr.val.prod hh.val,(hh.val.times hr.grad).plus (hr.val.times hh.grad),
    fun x y s => ?_⟩
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm (h _)]
  exact (hr.slope x y s).mul (hh.slope x y s)

theorem Toned.prod (hu : Toned U) (hv : Toned V) : Toned (fun x => U x*V x) := by
  obtain ⟨⟨_,hr⟩,_,hi⟩ := hu
  obtain ⟨⟨_,hs⟩,_,ht⟩ := hv
  simp only [Toned,Complex.mul_re,Complex.mul_im]
  exact ⟨⟨_,(hr.prod hs).minus (hi.prod ht)⟩,_,(hr.prod ht).plus (hi.prod hs)⟩

theorem Toned.pulse_prod (hu : Toned U) (hv : Toned V) (y x : E) :
    pulse (fun z => U z*V z) y x = pulse U y x*V x + U x*pulse V y x := by
  simpa only [pulse,zero_smul,add_zero,Pi.mul_def] using! ((hu.slope x y 0).mul (hv.slope x y 0)).deriv

end Exciton.Glaze
