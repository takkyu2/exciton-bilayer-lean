module

public import Exciton.MicaStart

/-! The two components of a bounded complex observation and their real expectation. -/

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

theorem Quiet.real (hu : Quiet U) : Quiet (fun x => (U x).re) := by
  obtain ⟨M,hm,h⟩ := hu.limit
  exact ⟨fun x y => Complex.continuous_re.comp (hu.cont x y),M,hm,fun x =>
    (Complex.abs_re_le_norm (U x)).trans (h x)⟩

theorem Quiet.imag (hu : Quiet U) : Quiet (fun x => (U x).im) := by
  obtain ⟨M,hm,h⟩ := hu.limit
  exact ⟨fun x y => Complex.continuous_im.comp (hu.cont x y),M,hm,fun x =>
    (Complex.abs_im_le_norm (U x)).trans (h x)⟩

theorem Quiet.length (hu : Quiet U) : Quiet (fun x => ‖U x‖) := by
  obtain ⟨M,hm,h⟩ := hu.limit
  exact ⟨fun x y => (hu.cont x y).norm,M,hm,fun x => by simpa using h x⟩

theorem Quiet.complex (hr : Quiet r) : Quiet (fun x => (r x : ℂ)) := by
  obtain ⟨M,hm,h⟩ := hr.limit
  exact ⟨fun x y => Complex.continuous_ofReal.comp (hr.cont x y),M,hm,fun x => by simpa using h x⟩

theorem Quiet.pair (hr : Quiet (fun x => (U x).re)) (hi : Quiet (fun x => (U x).im)) :
    Quiet U := by
  have he : U = fun x => ((U x).re:ℂ) + ((U x).im:ℂ)*Complex.I :=
    funext fun x => (Complex.re_add_im _).symm
  rw [he]
  obtain ⟨M,hm,h⟩ := hi.complex.limit
  refine hr.complex.plus ⟨fun x y => (hi.complex.cont x y).mul continuous_const,M,hm,fun x => ?_⟩
  rw [norm_mul,Complex.norm_I,mul_one]
  exact h x

theorem Quiet.solid (q : ℂ) : Quiet (fun _ : E => q) :=
  ⟨fun _ _ => continuous_const,‖q‖,norm_nonneg _,fun _ => le_rfl⟩

theorem Quiet.product (hu : Quiet U) (hv : Quiet V) : Quiet (fun x => U x*V x) := by
  obtain ⟨M,hm,h₁⟩ := hu.limit
  obtain ⟨K,hk,h₂⟩ := hv.limit
  refine ⟨fun x y => (hu.cont x y).mul (hv.cont x y),M*K,by positivity,fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (h₁ x) (h₂ x) (norm_nonneg _) hm

def tint (φ : (E → ℝ) → ℝ) (U : E → ℂ) : ℂ :=
  ⟨φ (fun z => (U z).re),φ (fun z => (U z).im)⟩

end Exciton.Glaze
