module

public import Exciton.PearlJoin

/-! Uniform correction estimates after the charged integral, including an absolute remainder. -/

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

structure Corrects (W : E →ₗ[ℝ] E) (f h : E → ℝ) (V : E → ℂ) (l : List E)
    (α : ℝ) (n : ℕ) : Prop where
  quiet : Quiet V
  bounded : ∀ z, |h z| ≤ 2
  parts : ∃ T δ κ, SmallFactor W T α electricRate electricSlack ∧ Follows W f h l δ ∧
    δ ≤ 1 ∧ upkeep^n*κ ≤ 1/1000 ∧ ∀ z, ‖V z - T z*(h z:ℂ)‖ ≤ κ

variable [FiniteDimensional ℝ E]

theorem Process.adjust (t₀ : Process W P electricRate f l α 2 n₀)
    (e : Tray l f g H D) (hu : PureTone P U) (hv : Corrects W f h V l α n₀)
    (ha : 0 < α) (x : E) :
    ‖glint l f (fun z => U z*V z) x - glint l f U x*(examine l f h x:ℂ)‖ ≤
      ‖glint l f U x‖/32 := by
  obtain ⟨T,δ,κ,ht,hh,hd,hk,hv'⟩ := hv.parts
  have hm := e.mean x
  have hx : ‖(examine l f h x:ℂ)‖ ≤ 2 := by
    change ‖(survey l f x h:ℂ)‖ ≤ 2
    rw [← hm.tint_real]
    exact hm.upper hh.head.quiet.complex (fun z => by simpa using hv.bounded z)
  have hc := t₀.join_cost hu ht hh ha.le hd x hx
  have hl := ((t₀.light (hu.beam W ha.le rate_pos.le) zero_lt_one
    (fun z => (hu.unit z).ge) (fun z => (hu.unit z).le)).2 x).1
  have h₁ := hm.close (hu.tone.quiet.product hv.quiet)
    ((hu.tone.quiet.product ht.tone.quiet).product hh.head.quiet.complex) (K:=κ)
    (fun z => by rw [mul_assoc,← mul_sub,norm_mul,hu.unit,one_mul]; exact hv' z)
  have h₂ : κ ≤ ‖glint l f U x‖/1000 := by
    apply le_of_mul_le_mul_left _ (pow_pos upkeep_pos n₀)
    linarith only [hk,hl]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₁ hc).trans ?_)
  linarith only [h₂,norm_nonneg (glint l f U x)]

end Exciton.Glaze
