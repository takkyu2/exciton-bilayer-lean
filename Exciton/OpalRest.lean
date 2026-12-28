module

public import Exciton.OpalSmall

/-! Subtract a constant linear phase from the derivative before taking the mean. -/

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

def rest (U : E → ℂ) (q : ℂ) (y x : E) := pulse U y x - q*U x

theorem Toned.rest (hu : Toned U) (q : ℂ) (y : E) : Quiet (Glaze.rest U q y) :=
  (hu.deriv _).minus ((Quiet.solid _).product hu.quiet)

theorem Mean.covar (h₀ : Mean φ) (hu : Quiet U) (hv : Quiet V) :
    tint φ (fun z => centre φ U z * centre φ V z) =
      tint φ (fun z => U z * V z) - tint φ U * tint φ V := by
  have he : (fun z => centre φ U z * centre φ V z) =
      fun z => U z * V z - tint φ V * U z - tint φ U * centre φ V z :=
    funext fun z => by unfold centre; ring
  rw [he,h₀.tint_sub ((hu.product hv).minus ((Quiet.solid _).product hu))
      ((Quiet.solid _).product (hv.centre _)),
    h₀.tint_sub (hu.product hv) ((Quiet.solid _).product hu),
    h₀.tint_mul _ hu,h₀.tint_mul _ (hv.centre _)]
  unfold centre
  rw [h₀.tint_sub hv (Quiet.solid _),h₀.tint_const]
  ring

variable [FiniteDimensional ℝ E] (e : Tray l f g H D)
include e

theorem Tray.rest (hu : Toned U) (q : ℂ) (y x : E) :
    Glaze.rest (glint l f U) q y x =
      tint (survey l f x) (Glaze.rest U q y) -
        tint (survey l f x) (fun z =>
          centre (survey l f x) U z * centre (survey l f x) (Glaze.scent g y) z) := by
  rw [(e.mean x).covar (V:=Glaze.scent g y) hu.quiet (e.scent y).val.complex]
  unfold Glaze.rest
  rw [e.report hu,(e.mean x).tint_sub (hu.deriv y) ((Quiet.solid q).product hu.quiet),
    (e.mean x).tint_mul _ hu.quiet,glint]
  ring

theorem Tray.rest_bound (hu : Toned U) (ht : 0 ≤ t) (q : ℂ) (y x : E)
    (he : ∀ z, ‖Glaze.rest U q y z‖ ≤ t*‖U z‖) :
    let φ := survey l f x
    ‖Glaze.rest (glint l f U) q y x‖ ≤
      t*rms φ U + rms φ (centre φ U) * rms φ (centre φ (Glaze.scent g y)) := by
  intro φ
  rw [e.rest hu]
  exact (norm_sub_le ..).trans (add_le_add
    (((e.mean x).rms_le (hu.rest q y)).trans ((e.mean x).rms_control (hu.rest q y) hu.quiet ht he))
    ((e.mean x).cauchy (hu.quiet.centre φ) ((e.scent y).val.complex.centre φ)))

end Exciton.Glaze
