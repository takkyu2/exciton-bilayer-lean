module

public import Exciton.SunSeries

/-! Passing a local second derivative formula to the intrinsic derivative at the center. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Solis
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter Topology Real
variable {R L h x y t a b c u v d δ : ℝ} {n m : ℕ}


variable {f g p v₀ : ℝ → ℝ}

theorem intrinsic (he : f =ᶠ[𝓝 x] v₀) (h : ∀ᶠ t in 𝓝 x, Second v₀ g p t) :
    Second f (deriv f) (deriv (deriv f)) x ∧ deriv (deriv f) x = p x := by
  have hv : ∀ᶠ t in 𝓝 x, HasDerivAt f (g t) t := by
    filter_upwards [h,he.eventuallyEq_nhds] with t ht hu
    exact ht.val.congr_of_eventuallyEq hu
  have h₁ : deriv f =ᶠ[𝓝 x] g := hv.mono fun _ h' => h'.deriv
  have hs : ∀ᶠ t in 𝓝 x, HasDerivAt (deriv f) (p t) t := by
    filter_upwards [h,h₁.eventuallyEq_nhds] with t ht hu
    exact ht.slope.congr_of_eventuallyEq hu
  have h₂ : deriv (deriv f) =ᶠ[𝓝 x] p := hs.mono fun _ h' => h'.deriv
  refine ⟨⟨?_,?_,h.self_of_nhds.cont.congr h₂.symm⟩,h₂.eq_of_nhds⟩
  · rw [h₁.eq_of_nhds]
    exact hv.self_of_nhds
  rw [h₂.eq_of_nhds]
  exact hs.self_of_nhds

theorem Second.add (ha : Second f g p x) {f' g' p' : ℝ → ℝ} (hb : Second f' g' p' x) :
    Second (fun t => f t + f' t) (fun t => g t + g' t) (fun t => p t + p' t) x :=
  ⟨ha.val.fun_add hb.val,ha.slope.fun_add hb.slope,ha.cont.add hb.cont⟩

theorem Second.sub (ha : Second f g p x) {f' g' p' : ℝ → ℝ} (hb : Second f' g' p' x) :
    Second (fun t => f t - f' t) (fun t => g t - g' t) (fun t => p t - p' t) x :=
  ⟨ha.val.fun_sub hb.val,ha.slope.fun_sub hb.slope,ha.cont.sub hb.cont⟩

theorem Second.log (ha : Second f g p x) (hh : f x ≠ 0) :
    Second (fun t => Real.log (f t)) (fun t => g t / f t)
      (fun t => p t / f t - (g t/f t)^2) x := by
  refine ⟨ha.val.log hh,?_,?_⟩
  · convert ha.slope.fun_div ha.val hh using 1
    field_simp
  have ht := ha.val.continuousAt
  exact (ha.cont.div ht hh).sub ((ha.slope.continuousAt.div ht hh).pow 2)

theorem Second.move (a : ℝ) (ha : Second f g p (x+a)) :
    Second (fun t => f (t+a)) (fun t => g (t+a)) (fun t => p (t+a)) x := by
  have ht := (hasDerivAt_id' x).add_const a
  have h₀ := ha.val.comp x ht
  have h₁ := ha.slope.comp x ht
  rw [mul_one] at h₀ h₁
  exact ⟨h₀,h₁,ha.cont.comp (f:=fun t => t+a) (x:=x) ht.continuousAt⟩

end Exciton.Solis
