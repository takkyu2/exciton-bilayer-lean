module

public import Exciton.AngularLoss

/-! At the real saddle each angular number derivative differs from a pure sine by a small Lipschitz error. -/

@[expose] public section
noncomputable section
open Finset Filter Topology Real
namespace Exciton.Cold
set_option backward.isDefEq.respectTransparency false

open Orbital Complex
open scoped ComplexOrder ComplexConjugate

variable {J : Type} [Fintype J] {q : J → Q} {p : J → ℂ} {z : Source}
    {β M R r : ℝ} {b s : Bool} {x y : ℂ}
variable {u θ : Tilt} {t : ℝ}

def path (u θ : Tilt) (t : ℝ) : Source := fun b => posLine (u b) (t * θ b)

@[simp] theorem path_zero (u θ : Tilt) : path u θ 0 = atReal u := by
  funext b; simp [path,atReal,posLine]

@[simp] theorem path_re (u θ : Tilt) (t : ℝ) (b : Bool) : (path u θ t b).re = u b := line_re ..

theorem path_length (u θ : Tilt) (ht : t ∈ Set.Icc (0:ℝ) 1) (b : Bool) :
    ‖path u θ t b - atReal u b‖ ≤ |θ b| := by
  rw [path,posLine,atReal,add_sub_cancel_left,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (abs_nonneg _) ht.2

theorem size_le (θ : Tilt) (b : Bool) : |θ b| ≤ size θ := by
  cases b
  · exact le_add_of_nonneg_right (abs_nonneg _)
  exact le_add_of_nonneg_left (abs_nonneg _)

theorem Saddle.on_path (hu : Saddle q p β u) (θ : Tilt) (t : ℝ) (b : Bool) :
    path u θ t b ∈ wall (β/10) := by
  change |(path u θ t b).re| ≤ _
  rw [path_re]
  exact hu.inner b

theorem Saddle.strip (hu : Saddle q p β u) (hb : 0 ≤ β) (θ : Tilt) (t : ℝ) :
    Strip β (path u θ t) := fun b => by rw [path_re]; linarith [hu.inner b]

def rise (q : J → Q) (p : J → ℂ) (u : Tilt) (b : Bool) := activity q p b true * Real.exp (u b)
def fall (q : J → Q) (p : J → ℂ) (u : Tilt) (b : Bool) := activity q p b false * Real.exp (-u b)
def weightSum (q : J → Q) (p : J → ℂ) (u : Tilt) : Tilt :=
  fun b => rise q p u b + fall q p u b

theorem lead_path (q : J → Q) (p : J → ℂ) (u θ : Tilt) (t : ℝ) (b : Bool) :
    lead q p b (path u θ t b) =
      ↑(rise q p u b - fall q p u b) * ↑(Real.cos (t * θ b)) +
        ↑(weightSum q p u b * Real.sin (t * θ b)) * I := by
  unfold lead path posLine weightSum rise fall
  rw [Complex.exp_add,neg_add,Complex.exp_add,Complex.exp_mul_I,← neg_mul,
    Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg]
  push_cast
  ring

theorem imbalance (h : Window q p β M) (hu : Saddle q p β u) (b : Bool) :
    |rise q p u b - fall q p u b| ≤ tiny β M := by
  have h₁ (b) : |(atReal u b).re| ≤ β/8 := by
    rw [atReal,ofReal_re]
    linarith [h.beta,hu.inner b]
  have he := h.minor h.beta (h₁ b) (h₁ (!b)) b
  rw [axes_eq,residual,hu.balanced,zero_sub,norm_neg] at he
  have hc := lead_path q p u 0 0 b
  simp only [path_zero,zero_mul,Real.cos_zero,Real.sin_zero,ofReal_one,mul_one,
    mul_zero,ofReal_zero,add_zero] at hc
  rwa [hc,Complex.norm_real,Real.norm_eq_abs] at he

theorem weight_lower [Nonempty J] (h : Window q p β M) (u : Tilt) (b : Bool) :
    lower β M ≤ weightSum q p u b := by
  have hp := lower_pos β h.pos
  have hs := h.activity_lower b true
  have ht := h.activity_lower b false
  unfold weightSum rise fall
  rcases le_total 0 (u b) with h'|h'
  · exact (hs.trans (le_mul_of_one_le_right (hp.le.trans hs) (Real.one_le_exp_iff.mpr h'))).trans
      (le_add_of_nonneg_right (mul_nonneg (hp.le.trans ht) (Real.exp_pos _).le))
  exact (ht.trans (le_mul_of_one_le_right (hp.le.trans ht)
    (Real.one_le_exp_iff.mpr (neg_nonneg.mpr h')))).trans
    (le_add_of_nonneg_left (mul_nonneg (hp.le.trans hs) (Real.exp_pos _).le))

theorem phase_mean (h : Window q p β M) (hu : Saddle q p β u)
    (θ : Tilt) (ht : t ∈ Set.Icc (0:ℝ) 1) (b : Bool) :
    ‖mean q p b (path u θ t) - ↑(weightSum q p u b * Real.sin (t * θ b)) * I‖ ≤
      2 * tiny β M * size θ := by
  have h₀ : ∀ a, atReal u a ∈ wall (β/10) := fun a => hu.inner a
  have ht' := h.two_changes h.beta b (hu.on_path θ t) h₀
  have he : mean q p b (path u θ t) - ↑(weightSum q p u b * Real.sin (t * θ b)) * I =
      (residual q p b (path u θ t) - residual q p b (atReal u)) +
        ↑(rise q p u b - fall q p u b) * ↑(Real.cos (t * θ b)-1) := by
    have hc := lead_path q p u θ 0 b
    simp only [path_zero,zero_mul,Real.cos_zero,Real.sin_zero,ofReal_one,mul_one,mul_zero,
      ofReal_zero,add_zero] at hc
    rw [residual,residual,lead_path,hc,hu.balanced,ofReal_sub (Real.cos _),ofReal_one]
    ring
  have hcs : |Real.cos (t * θ b) - 1| ≤ size θ := by
    have hh := Real.abs_cos_sub_cos_le (t*θ b) 0
    rw [Real.cos_zero,sub_zero,abs_mul,abs_of_nonneg ht.1] at hh
    exact hh.trans ((mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (size_le θ b))
  rw [he]
  apply (norm_add_le ..).trans
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  have hp := tiny_pos β h.pos
  have hh := ht'.trans (mul_le_mul_of_nonneg_left
    (add_le_add (path_length u θ ht false) (path_length u θ ht true)) hp.le)
  have hh' := mul_le_mul (imbalance h hu b) hcs (abs_nonneg _) hp.le
  unfold size at *
  linarith

end Exciton.Cold
