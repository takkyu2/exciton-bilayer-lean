module

public import Exciton.PearlPass

/-! Exact formula for a two-stage real integral evaluated in an allowed background. -/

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

variable [FiniteDimensional ℝ E]

theorem Tray.complete (e : Tray m f' g H D) (hl : Frame (l++m)) (hm : ∀ a ∈ m, a ∈ S₀)
    (hp : ∀ y ∈ S₀, pool l r y = observed f' h (cap l y)) (hh : Quiet h) (hx : x ∈ S₀) :
    pool (l++m) r x = observed (sweep m f') (examine m f' h) (cap (l++m) x) := by
  rw [pool_append,pool_eq_on hm hp hx,pool_cap (fun a ha => hl.cross ha)]
  exact ((e.frame.observe e.jet e.small hh).2 _).trans (by rw [hl.cap_split]; rfl)

theorem Tray.complete_pair (e : Tray m f' g H D) (hl : Frame (l++m)) (hm : ∀ a ∈ m, a ∈ S₀)
    (hL : ∀ a ∈ l, L₀ a = 0) (hq : ∀ i, phasor L₀ (Q i) = 1)
    (h₀ : ∀ x, Mean (fun r => A₁ r x)) (ha : ∀ r, Quiet r → Quiet (A₁ r))
    (hp : ∀ r, Quiet r → ∀ x ∈ S₀,
      pool l (addFields Q k (observed f r)) x = observed f' (A₁ r) (cap l x))
    (hv : Quiet V) (hx : x ∈ S₀) :
    pool (l++m) (addFields Q k (observed f (fun z => (phasor L₀ z * V z).re))) x =
      observed (sweep m f') (fun z =>
        (glint m f' (fun y => phasor L₀ y * dye A₁ V y) z).re) (cap (l++m) x) := by
  have hh : Quiet (dye A₁ V) := Quiet.pair (ha _ hv.real) (ha _ hv.imag)
  exact e.complete hl hm (fun _ hy => phase_pass hL hq h₀ hp hv hy)
    ((phasor_pure L₀).tone.quiet.product hh).real hx

theorem Tray.blank (e : Tray m f' g H D) (hl : Frame (l++m)) (hm : ∀ a ∈ m, a ∈ S₀)
    (hp : ∀ y ∈ S₀, pool l r y = shell f' (cap l y)) (hx : x ∈ S₀) :
    pool (l++m) r x = shell (sweep m f') (cap (l++m) x) := by
  have hh := e.complete hl hm (h:=fun _ => 1)
    (fun y hy => by rw [hp _ hy,observed,mul_one]) (Quiet.fixed _) hx
  have he : ∀ y, examine m f' (fun _ => 1) y = 1 := fun y => (e.mean y).fixed _
  rwa [observed,he,mul_one] at hh

end Exciton.Glaze
