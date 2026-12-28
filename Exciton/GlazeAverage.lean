module

public import Exciton.GlazeStein

/-! An exact covariance correction preserves the graph under one-dimensional smoothing. -/

@[expose] public section
noncomputable section
open Finset
namespace Exciton.Glaze
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W B C L M : E →ₗ[ℝ] E} {A F : E → E} {z x y : E} {d c u v : ℝ}

open MeasureTheory
variable {a : E} {ℓ T : E →ₗ[ℝ] ℝ} {P H : ℝ → E →ₗ[ℝ] E}
    {s t b : ℝ} {p : ℝ → ℝ}

theorem order_duo (hm : StrictMono (score P ℓ a))
    (ht : ∀ s t, s ≠ t → 0 ≤ b+T (reply P ℓ a s t y)) (s t : ℝ) :
    duo (fun x => ℓ (P x y)) (fun x => T (P x a)) s t ≤
    duo (score P ℓ a) (fun x => T (P x y) + x*b) s t := by
  by_cases hst : s=t
  · simp only [duo,hst,sub_self,mul_zero,le_refl]
  have hw : 0 ≤ (score P ℓ a t-score P ℓ a s)*(t-s) := by
    rcases lt_or_gt_of_ne hst with h|h
    · exact mul_nonneg (sub_nonneg.mpr (hm h).le) (sub_nonneg.mpr h.le)
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hm h).le) (sub_nonpos.mpr h.le)
  have hh := mul_nonneg hw (ht s t hst)
  rw [mul_add,reply_eval hst (hm.injective.ne hst)] at hh
  unfold duo
  linarith only [hh]

structure Line (p : ℝ → ℝ) (P H : ℝ → E →ₗ[ℝ] E) (ℓ : E →ₗ[ℝ] ℝ) (a : E) : Prop where
  tilt : Tilt p (score P ℓ a)
  slope : ∀ x y, HasDerivAt (fun t => P t y) (H x y) x
  pos : ∀ x, 0 < 1+ℓ (H x a)
  moments : ∀ (y : E) (T : E →ₗ[ℝ] ℝ), Joint p (score P ℓ a) (fun x => T (P x y))
  cross : ∀ (y : E) (T : E →ₗ[ℝ] ℝ), Joint p (fun x => ℓ (P x y)) (fun x => T (P x a))
  integrable : ∀ (y : E) (T : E →ₗ[ℝ] ℝ), FiniteMean p (fun x => T (H x y))

def Smooths (p : ℝ → ℝ) (P H : ℝ → E →ₗ[ℝ] E) (ℓ : E →ₗ[ℝ] ℝ) (a : E) (F : E → E) :=
  ∀ (y : E) (T : E →ₗ[ℝ] ℝ), T (F y) =
    Expect p (fun x => T (H x y)) - scatter p (fun x => ℓ (P x y)) (fun x => T (P x a))

variable [FiniteDimensional ℝ E]

theorem Line.affine (hl : Line p P H ℓ a) (hf : Smooths p P H ℓ a F)
    (ht : ∀ s t, s ≠ t → 0 ≤ b+T (reply P ℓ a s t y)) :
    0 ≤ b + T (F y) := by
  rw [hf y T]
  exact hl.tilt.bound (hl.moments y T) (hl.cross y T) (hl.integrable y T)
    (fun x => linear_deriv (hl.slope x y) T) (order_duo (score_mono hl.slope hl.pos) ht)

theorem Line.graph (hl : Line p P H ℓ a) (hf : Smooths p P H ℓ a F)
    (hb : Fits W (B+ℓ.smulRight a) d) (hb' : Fits W B d)
    (hg : ∀ r, Graph W (B+ℓ.smulRight a) (H r) z d c) :
    Graph W B F z d c := by
  refine margin_nonneg.mpr fun y => ?_
  let T := tangent W B d (y-z) (F y)
  let b := margin W B d c (y-z) (F y) - T (F y)
  have hi (s t : ℝ) (hst : s ≠ t) : 0 ≤ b+T (reply P ℓ a s t y) := by
    have hm := margin_nonneg.mp (line_graph hl.slope hl.pos hb hg hst) y
    have ht := hm.trans (hb'.support (y-z) (F y) _)
    rw [map_sub] at ht
    dsimp only [b,T]
    linarith only [ht]
  have hv := hl.affine hf hi
  dsimp only [b] at hv
  rwa [sub_add_cancel] at hv

end Exciton.Glaze
