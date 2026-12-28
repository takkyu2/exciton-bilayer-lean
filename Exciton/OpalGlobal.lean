module

public import Exciton.OpalForward

/-! The complete covariance with a global real observable has no factor from the number of scales. -/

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

variable [FiniteDimensional ℝ E]

theorem Tray.bounded (h : Tray l f g H D) (hv : Quiet V) : Quiet (glint l f V) := by
  have he := ((h.frame.ready h.jet h.small).survey (h.jet.enlarge
    (by linarith only [h.jet.nn]))).2
  exact Quiet.pair (he _ hv.real) (he _ hv.imag)

theorem Process.forward (t₀ : Process W P τ f l α γ n₀)
    (hu : Beam W P U α τ) (hv : Quiet V)
    (hh : Follows W f h l δ)
    (he : ∀ z, ‖V z-U z*(h z:ℂ)‖ ≤ 1000*τ*δ*α*‖U z‖) (x : E) :
    ‖glint l f V x - glint l f U x*(examine l f h x:ℂ)‖ ≤
      1000*τ*δ*γ*‖glint l f U x‖ := by
  induction t₀ generalizing h U V with
  | stop => exact he x
  | @step f l m α β γ n e hl hc hs _ ih =>
    obtain ⟨_,_,_,ha⟩ := e.lantern hl hc
    have hn := ha.pos
    have ht := ha.tiny
    have hd : 0 ≤ δ := (norm_nonneg _).trans ((Classical.choose_spec hh.head).2 x)
    rw [glint_append,glint_append,examine_append]
    refine ih (ha.pass hu (by linarith only [hs,hn])) (ha.bounded hv) hh.tail (fun z => ?_)
    apply (hu.forward ha hv hh.head (by positivity) he z).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    unfold upkeep
    linarith only [mul_le_mul_of_nonneg_left hs (mul_nonneg ht hd),
      mul_nonneg (mul_nonneg ht hd) hn.le]

theorem Process.global_cov (t₀ : Process W P τ f l α γ n₀) (hu : Beam W P U α τ)
    (hh : Follows W f h l δ) (ht : 0 ≤ τ) (ha : 0 ≤ α) (x : E) :
    ‖glint l f (fun z => U z*(h z:ℂ)) x - glint l f U x*(examine l f h x:ℂ)‖ ≤
      1000*τ*δ*γ*‖glint l f U x‖ := by
  have hd : 0 ≤ δ := (norm_nonneg _).trans ((Classical.choose_spec hh.head).2 x)
  refine t₀.forward hu (hu.tone.quiet.product hh.head.quiet.complex) hh (fun z => ?_) x
  rw [sub_self,norm_zero]; positivity

end Exciton.Glaze
