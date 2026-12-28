module

public import Exciton.OpalMean

/-! Complex linearity and domination by the real mean. -/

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

variable (h₀ : Mean φ)
include h₀

theorem Mean.tint_const (q : ℂ) : tint φ (fun _ => q) = q := by
  simp [tint,h₀.fixed]

theorem Mean.tint_add (hu : Quiet U) (hv : Quiet V) :
    tint φ (fun x => U x + V x) = tint φ U + tint φ V := by
  apply Complex.ext <;> simp only [tint,Complex.add_re,Complex.add_im,
    h₀.plus hu.real hv.real,h₀.plus hu.imag hv.imag]

theorem Mean.tint_sub (hu : Quiet U) (hv : Quiet V) :
    tint φ (fun x => U x - V x) = tint φ U - tint φ V := by
  apply Complex.ext <;> simp only [tint,Complex.sub_re,Complex.sub_im,
    h₀.minus hu.real hv.real,h₀.minus hu.imag hv.imag]

theorem Mean.tint_mul (q : ℂ) (hu : Quiet U) :
    tint φ (fun x => q * U x) = q * tint φ U := by
  apply Complex.ext
  · simp only [tint,Complex.mul_re,h₀.minus ((Quiet.fixed _).prod hu.real)
      ((Quiet.fixed _).prod hu.imag),h₀.scale _ hu.real,h₀.scale _ hu.imag]
  · simp only [tint,Complex.mul_im,h₀.plus ((Quiet.fixed _).prod hu.imag)
      ((Quiet.fixed _).prod hu.real),h₀.scale _ hu.real,h₀.scale _ hu.imag]

theorem Mean.tint_real (r : E → ℝ) : tint φ (fun x => (r x:ℂ)) = (φ r:ℂ) := by
  apply Complex.ext <;> simp [tint,h₀.fixed]

theorem Mean.tint_norm (hu : Quiet U) : ‖tint φ U‖ ≤ φ (fun x => ‖U x‖) := by
  let q := tint φ U
  by_cases hq : q = 0
  · change ‖q‖ ≤ _
    rw [hq,norm_zero]
    exact h₀.nn hu.length (fun _ => norm_nonneg _)
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hq)
  have he := h₀.mono ((hu.product (Quiet.solid (conj q))).real)
    ((Quiet.fixed ‖q‖).prod hu.length) (fun x => by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul,Complex.norm_conj,mul_comm])
  rw [h₀.scale _ hu.length] at he
  have ht := h₀.tint_mul (conj q) hu
  change tint φ _ = conj q*q at ht
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq] at ht
  have ha := congrArg Complex.re ht
  simp only [tint,Complex.ofReal_re,mul_comm (conj q)] at ha
  rw [ha,sq] at he
  exact he

end Exciton.Glaze
