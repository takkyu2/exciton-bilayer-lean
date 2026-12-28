module

public import Exciton.RealActivity

/-! Complex excursions around real reweightings at exchange-scale temperatures. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton.Weak
set_option backward.isDefEq.respectTransparency false

open Expansion
open scoped ComplexConjugate Kronecker
variable {X E Y : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    {g : Net X E} {Ω I T : Finset E} {m d n C Δ : ℕ} {U β b t x : ℝ} {A B : E → ℝ}
    {a : X → Y} {z : ℂ} {y : E → ℂ} {f f' : E → ℝ}

variable {l : ℝ} {obs : (E → ℂ) → Mat (Sector X m)}

def Aperture (g : Net X E) (Ω : Finset E) (m : ℕ) (U β : ℝ)
    (A B : E → ℝ) (z : ℂ) (C : ℕ) :=
  ∀ y, (∀ i ∈ Ω, ‖y i‖ ≤ radius C) →
    Bound (active Ω (matrix g m U β A B z) (bond g m β A B z) y -
      active Ω (matrix g m U β A B 0) (bond g m β A B 0) y) 1

theorem Flexible.control (hg : Proper g) (hm : m ≤ Fintype.card X)
    (h : Flexible g Ω m U β (radius C) (cost C)) (hδ : Aperture g Ω m U β A B z C)
    (hl : 0 ≤ l)
    (ho : ∀ (x : E → ℂ) (i : E), Differentiable ℂ fun z : ℂ => obs (x + z • mask {i}))
    (hl' : ∀ y, (∀ i ∈ Ω, ‖y i‖ ≤ radius C) → Bound (obs y) l) :
    Control (mixed (fun S => moment Ω (matrix g m U β A B z) (bond g m β A B z) obs (mask S))) Ω
      (l * (Real.exp 1 * Z g m U β 0 0)) C := by
  let _ := fixed_nonempty hm
  let W := matrix g m U β A B z
  let V := bond g m β A B z
  have hp := (Z_pos g hm U β 0 0).le
  intro I hI T _ hd
  let D := (Ω \ (I ∪ T)).card
  have hex (y : E → ℂ) (hy : ∀ i ∈ I, ‖y i‖ ≤ radius C)
      (hx : ∀ i ∉ I, y i = mask T i) :
      ‖moment Ω W V obs y‖ ≤ l * (Real.exp (1 + (I.card + D * cost C)) * Z g m U β 0 0) := by
    have hr : ∀ i ∈ Ω, ‖y i‖ ≤ radius C := by
      intro i _
      by_cases hi : i ∈ I
      · exact hy i hi
      rw [hx i hi]
      exact mask_le C _ _
    rw [Real.exp_add,mul_assoc (Real.exp 1)]
    exact (trace_switch (hδ _ hr) (hl' _ hr) hl).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h.zero_disk hg hm A B hI hy hx) (Real.exp_pos _).le) hl)
  refine (subtotal_disk (moment_along Ω W V ho) (radius_gt C) hd hex).trans ?_
  rw [Real.exp_add,Real.exp_add,Real.exp_nat_mul,← mul_one (I.card:ℝ),Real.exp_nat_mul]
  have h₀ := (miss_pos C).le
  have h₁ := pow_le_pow_left₀ (show 0 ≤ Real.exp 1 * (2 / radius C) by
    have : 0 < radius C := by linarith [radius_gt C]
    positivity) (schwarz_factor C) I.card
  calc
    _ = l * (Real.exp 1 * Z g m U β 0 0) * miss C ^ D *
        (Real.exp 1 * (2 / radius C)) ^ I.card := by rw [miss,mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)

end Exciton.Weak
