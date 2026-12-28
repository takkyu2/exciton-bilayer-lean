module

public import Exciton.Window

/-! A positive lower bound for both activities, and opposite signs on the two real faces. -/

@[expose] public section
noncomputable section
open Finset Filter Topology Real
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Complex
open scoped ComplexOrder ComplexConjugate

variable {J : Type} [Fintype J] {q : J → Q} {p : J → ℂ} {z : Source}
    {β M R r : ℝ} {b s : Bool} {x y : ℂ}

theorem Window.beta (h : Window q p β M) : 2000 ≤ β := by linarith [h.cold]

theorem Window.scale_between (h : Window q p β M) :
    0 < tiny β M ∧ tiny β M ≤ lower β M ∧ 4 * lower β M ≤ peak β M := by
  have ht := tiny_pos β h.pos
  exact ⟨ht,by linarith [tiny_gain h.cold h.pos],peak_gain h.beta h.pos⟩

theorem Window.opposite (h : Window q p β M) (b s : Bool) :
    activity q p b s * Real.exp (-(β/10)) ≤ lower β M := by
  exact (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (h.activity_le
    (by linarith [h.beta]) b s)) (Real.exp_pos _).le).trans
      (opposite_small (by linarith [h.beta]) h.pos)

variable [Nonempty J]

theorem Window.face_curvature (h : Window q p β M) (b s : Bool) :
    4 * peak β M ≤ (susceptibility q p b ↑(direction s * (β/10))).re + tiny β M := by
  let u := direction s * (β/10)
  let w := axes b u 0
  have hz : 0 < series q p w := by
    simpa [w] using series_positive h.coeff q b u 0
  have hn := norm_pos_iff.mpr hz.ne'
  have hV : 4 * peak β M ≤ (spread q p b (mean q p b w) w / series q p w).re := by
    have h₀ : ((mean q p b w).re:ℂ) = mean q p b w := by
      simpa [w] using h.real_mean b u 0
    have hl := h.fluct b s (mean q p b w).re
    change 4 * peak β M * ‖series q p w‖ ≤ (spread q p b ↑(mean q p b w).re w).re at hl
    rw [h₀] at hl
    have he : ∀ a : ℂ, (a / series q p w).re = a.re / ‖series q p w‖ := by
      intro a
      rw [div_eq_mul_inv,positive_eq_norm hz,← ofReal_inv,Complex.mul_re,ofReal_im,ofReal_re,mul_zero,sub_zero,
        norm_real,Real.norm_eq_abs,abs_of_pos hn,div_eq_mul_inv]
    rw [he,le_div_iff₀ hn]
    exact hl
  have hw : (u:ℂ) ∈ wall (β/10) := by
    change |(u:ℂ).re| ≤ _
    rw [ofReal_re,show u = direction s * (β/10) from rfl,abs_mul,abs_direction,one_mul,abs_of_nonneg (by linarith [h.beta] : 0 ≤ β/10)]
  have h₀ : (0:ℂ) ∈ wall (β/10) := by
    change |(0:ℂ).re| ≤ _
    simp; linarith [h.beta]
  have he := (Complex.re_le_norm _).trans (h.susceptibility_error h.beta b hw h₀)
  rw [Complex.sub_re] at he
  exact hV.trans (by unfold w; linarith)

theorem Window.activity_lower (h : Window q p β M) (b s : Bool) :
    lower β M ≤ activity q p b s := by
  have ht := h.face_curvature b s
  obtain ⟨h₁,h₂,h₃⟩ := h.scale_between
  apply le_of_mul_le_mul_right _ (Real.exp_pos (β/10))
  rw [← peak_eq]
  cases s <;> simp [susceptibility,direction,← Complex.ofReal_neg,← Complex.ofReal_exp,
    ← Complex.ofReal_mul,-Complex.ofReal_div] at ht
  · linarith [h.opposite b true]
  linarith [h.opposite b false]

theorem Window.outward (h : Window q p β M) (b s : Bool) (hy : |y.re| ≤ β/10) :
    0 < direction s * (mean q p b (axes b ↑(direction s * (β/10)) y)).re := by
  have he : |((direction s * (β/10):ℝ):ℂ).re| ≤ β/8 := by
    rw [ofReal_re,abs_mul,abs_direction,one_mul,abs_of_nonneg (by linarith [h.beta] : 0 ≤ β/10)]
    linarith [h.beta]
  have ht := abs_le.mp ((Complex.abs_re_le_norm _).trans
    (h.minor h.beta he (le_trans hy (by linarith [h.beta])) b))
  have hp := mul_le_mul_of_nonneg_right (h.activity_lower b s) (Real.exp_pos (β/10)).le
  rw [← peak_eq] at hp
  obtain ⟨h₁,h₂,h₃⟩ := h.scale_between
  simp only [residual,axes_self,Complex.sub_re,lead] at ht
  cases s <;> simp [direction,← Complex.ofReal_neg,← Complex.ofReal_exp,← Complex.ofReal_mul,
    -Complex.ofReal_div] at ht ⊢
  · linarith [h.opposite b true]
  linarith [h.opposite b false]

end Exciton.Cold
