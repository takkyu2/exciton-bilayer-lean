module

public import Exciton.PearlBeacon

/-! Read off the corrected charged integral and the real density on the same frame. -/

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

def charged (L₀ : E →ₗ[ℝ] ℝ) (V : E → ℂ) (z : E) := (phasor L₀ z * V z).re

variable [FiniteDimensional ℝ E]

theorem Schedule.signal (hs : Schedule W (volts L₀) electricRate m α 2 n₀)
    (he : Shining W f' m) (e : Tray m f' g H D) (hd : D ≤ 1/12000)
    (hl : Frame (l++m)) (hm : ∀ a ∈ m, a ∈ S₀)
    (hp : ∀ y ∈ S₀, pool l (addFields Q k (shell f)) y = shell f' (cap l y))
    (hr : ∀ y, addFields Q k (shell f) (-y) = addFields Q k (shell f) y)
    (hL : ∀ a ∈ l, L₀ a = 0) (hq : ∀ i, phasor L₀ (Q i) = 1)
    (h₀ : ∀ x, Mean (fun r => A₁ r x)) (hu : ∀ r, Quiet r → Quiet (A₁ r))
    (hb : ∀ r, Quiet r → ∀ x ∈ S₀,
      pool l (addFields Q k (observed f r)) x = observed f' (A₁ r) (cap l x))
    (ha : 0 < α) (hh : Quiet h) (hv : Quiet V) (hc : Corrects W f' (A₁ h) (dye A₁ V) m α n₀) :
    ∃ r, Beacon W α n₀ r ∧ SignalBound (cap (l++m)) (· ∈ S₀) r
      (pool (l++m) (addFields Q k (shell f)))
      (pool (l++m) (addFields Q k (observed f h)))
      (pool (l++m) (addFields Q k (observed f (charged L₀ V)))) := by
  obtain ⟨S,hi,hf⟩ := swept_parity hl hm hp hr
  have h₁ := hs.process he
  refine ⟨_,h₁.beacon ha,fun _ hx => e.decay hd hl hm hp hr hx,?_,fun x hx => ?_⟩
  · have h₂ := (hs.central he e hi hf ha hc).2
    unfold charged
    rw [e.complete_pair hl hm hL hq h₀ hu hb hv S₀.zero_mem,
      e.complete hl hm (hb _ hh) (hu _ hh) S₀.zero_mem,e.blank hl hm hp S₀.zero_mem,
      map_zero,observed,observed]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le)
  unfold charged
  rw [e.complete_pair hl hm hL hq h₀ hu hb hv hx,e.blank hl hm hp hx,observed,abs_mul,
    abs_of_pos (show 0 < shell _ _ from Real.exp_pos _),mul_comm (shell _ _)]
  exact mul_le_mul_of_nonneg_right (h₁.off_center e (phasor_pure L₀) hc ha _) (Real.exp_pos _).le

end Exciton.Glaze
