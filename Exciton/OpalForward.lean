module

public import Exciton.OpalCoat

/-! Carry an error measured relative to a charged amplitude through one further block. -/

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

variable [FiniteDimensional ℝ E] (e : Lantern W P l α τ f g H D)
include e

theorem Beam.forward (hu : Beam W P U α τ) (hv : Quiet V)
    (hh : Coated W h δ) (hk : 0 ≤ K)
    (he : ∀ z, ‖V z-U z*(h z:ℂ)‖ ≤ K*‖U z‖) (x : E) :
    ‖glint l f V x - glint l f U x*(examine l f h x:ℂ)‖ ≤
      (K*upkeep+300*τ*δ*α)*‖glint l f U x‖ := by
  let φ := survey l f x
  have hm : Mean φ := e.mean x
  have ht := hu.tone.quiet
  have hr := ht.product hh.quiet.complex
  have hd := (hm.rms_le (hv.minus hr)).trans (hm.rms_control (hv.minus hr) ht hk he)
  rw [hm.tint_sub hv hr] at hd
  have hb : rms φ U ≤ upkeep*‖glint l f U x‖ := e.rms hu x
  let Z := glint l f (fun z => U z*(h z:ℂ)) x
  have he' : ‖glint l f V x - Z‖ ≤ K*(upkeep*‖glint l f U x‖) :=
    hd.trans (mul_le_mul_of_nonneg_left hb hk)
  apply (norm_sub_le_norm_sub_add_norm_sub _ Z _).trans
  rw [add_mul,mul_assoc K]
  exact add_le_add he' (hh.covar e hu x)

end Exciton.Glaze
