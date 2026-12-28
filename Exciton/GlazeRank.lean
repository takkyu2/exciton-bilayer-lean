module

public import Exciton.GlazeSecant

/-! Rank one covariance and the exact change of the response on a secant. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

variable {a : E} {ℓ T : E →ₗ[ℝ] ℝ} {P H : ℝ → E →ₗ[ℝ] E} {s t : ℝ}

def score (P : ℝ → E →ₗ[ℝ] E) (ℓ : E →ₗ[ℝ] ℝ) (a : E) (t : ℝ) :=
  t + ℓ (P t a)

def drift (P : ℝ → E →ₗ[ℝ] E) (ℓ : E →ₗ[ℝ] ℝ) (a : E) (s t : ℝ) (y : E) :=
  (ℓ (P t y) - ℓ (P s y)) / (score P ℓ a t - score P ℓ a s)

def reply (P : ℝ → E →ₗ[ℝ] E) (ℓ : E →ₗ[ℝ] ℝ) (a : E) (s t : ℝ) (y : E) :=
  chord P s t y - drift P ℓ a s t y • chord P s t a

theorem reply_drift (hst : s < t) (h : score P ℓ a s < score P ℓ a t) (y : E) :
    ℓ (reply P ℓ a s t y) = drift P ℓ a s t y := by
  have hs := sub_pos.mpr hst
  have ht := sub_pos.mpr h
  unfold score at ht
  simp only [reply,drift,score,chord_apply,map_sub,map_smul,smul_eq_mul]
  field_simp
  ring

theorem reply_graph (hst : s < t) (h : score P ℓ a s < score P ℓ a t)
    (hg : Graph W (B+ℓ.smulRight a) (chord P s t) z d c) :
    Graph W B (reply P ℓ a s t) z d c := by
  refine hg.schur fun y => ?_
  rw [LinearMap.smulRight_apply,reply_drift hst h,map_sub,map_smul]
  rfl

theorem reply_swap (P : ℝ → E →ₗ[ℝ] E) (ℓ : E →ₗ[ℝ] ℝ) (a : E) (s t : ℝ) :
    reply P ℓ a s t = reply P ℓ a t s := by
  have h : chord P s t = chord P t s := by
    unfold chord
    rw [← neg_sub t s,← neg_sub (P s) (P t),inv_neg,neg_smul,smul_neg]
  funext y
  unfold reply drift
  rw [h,← neg_sub (ℓ (P s y)) (ℓ (P t y)),← neg_sub (score P ℓ a s) (score P ℓ a t),
    neg_div_neg_eq]

theorem reply_eval (hst : s ≠ t) (h : score P ℓ a s ≠ score P ℓ a t) (y : E)
    (T : E →ₗ[ℝ] ℝ) :
    (score P ℓ a t - score P ℓ a s) * (t-s) * T (reply P ℓ a s t y) =
      (score P ℓ a t - score P ℓ a s) * (T (P t y) - T (P s y)) -
      (ℓ (P t y) - ℓ (P s y)) * (T (P t a) - T (P s a)) := by
  have h₁ := sub_ne_zero.mpr (Ne.symm hst)
  have h₂ := sub_ne_zero.mpr (Ne.symm h)
  simp only [reply,drift,chord_apply,map_sub,map_smul,smul_eq_mul]
  field_simp

variable [FiniteDimensional ℝ E]

theorem line_graph (hp : ∀ x y, HasDerivAt (fun t => P t y) (H x y) x)
    (ha : ∀ r, 0 < 1+ℓ (H r a))
    (hb : Fits W (B+ℓ.smulRight a) d) (hg : ∀ r, Graph W (B+ℓ.smulRight a) (H r) z d c)
    (hst : s ≠ t) : Graph W B (reply P ℓ a s t) z d c := by
  have hm : StrictMono (score P ℓ a) := score_mono hp ha
  rcases lt_or_gt_of_ne hst with h|h
  · exact reply_graph h (hm h) (chord_graph hp hb hg h)
  rw [reply_swap]
  exact reply_graph h (hm h) (chord_graph hp hb hg h)

end Exciton.Glaze
