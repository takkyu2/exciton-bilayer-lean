module

public import Exciton.PearlDecay

/-! The amplitude and its two displacement bounds independently of the global constraint. -/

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

variable {L₀ : E →ₗ[ℝ] ℝ} {S₀ : Submodule ℝ E}
open Boreas.Vortex

variable {Ω Ω' : (E →ₗ[ℝ] E) → (E →ₗ[ℝ] E) → Prop}
    {H' : E → E →ₗ[ℝ] E} {A₁ : (E → ℝ) → E → ℝ}
    {W' M' : E →ₗ[ℝ] E} {ζ ξ : ℝ}

variable {I₀ : Type} [Fintype I₀] {Q : I₀ → E} {k : I₀ → ℝ} {f' : E → ℝ}

structure Beacon (W : E →ₗ[ℝ] E) (α : ℝ) (n : ℕ) (r : E → ℝ) : Prop where
  nn : ∀ z, 0 ≤ r z
  low : 1 ≤ upkeep^n*r 0
  high : ∀ z, r z ≤ 1
  turn : ∀ x w, r (x+w) ≤ Real.exp (electricRate*2*‖W w‖)*r x
  near : ∀ j : ℕ, ∀ w, DualBound W w (10*α*(7/5)^j) →
    ∀ x, r (x+w) ≤ 2*upkeep^j*r x

structure SignalBound (B : E →ₗ[ℝ] E) (S : E → Prop) (r Z M₀ C₀ : E → ℝ) : Prop where
  decay : ∀ x, S x → Z x ≤ Real.exp (-(‖B x‖^2)/3)*Z 0
  start : r 0*(M₀ 0-Z 0/32) ≤ C₀ 0
  shift : ∀ x, S x → |C₀ x| ≤ 3*r (B x)*Z x

variable [FiniteDimensional ℝ E]

theorem Process.beacon (t₀ : Process W (volts L₀) electricRate f l α 2 n₀)
    (ha : 0 < α) : Beacon W α n₀ (fun z => ‖glint l f (phasor L₀) z‖) := by
  have hu := phasor_pure L₀
  have hb := hu.beam W ha.le rate_pos.le
  obtain ⟨he,h₁⟩ := t₀.light hb zero_lt_one (fun z => (hu.unit z).ge) (fun z => (hu.unit z).le)
  refine ⟨fun z => norm_nonneg _,(h₁ _).1,fun z => (h₁ z).2,he.growth,fun j w hw x => ?_⟩
  have hp := t₀.price hb hw zero_lt_one (fun z => (hu.unit z).ge)
    (K:=1) (fun z => by rw [hu.unit,one_mul]) x
  simpa only [one_mul] using hp

end Exciton.Glaze
