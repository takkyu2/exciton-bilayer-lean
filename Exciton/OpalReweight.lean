module

public import Exciton.OpalDisturb

/-! Exact translation of an observation with its unnormalized density. -/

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

theorem Mild.change_post (j : Mild f g H D a) (w x : E) (t : ℝ) :
    post f a x t * changeOf f w (x+t • a) =
      changeOf (smooth f a) w x * post f a (x+w) t := by
  have he : changeOf (smooth f a) w x = (mass f a x)⁻¹ * mass f a (x+w) := by
    rw [changeOf,smooth,smooth,sub_neg_eq_add,Real.exp_add,Real.exp_neg,
      Real.exp_log (j.mass_pos _),Real.exp_log (j.mass_pos _)]
  rw [he,post,post,mul_assoc,mul_assoc,mul_inv_cancel_left₀ (j.mass_pos _).ne']
  rw [grain,changeOf,← Real.exp_add,grain,add_right_comm x w]
  congr 2
  ring

theorem Mild.change_watch (j : Mild f g H D a) (w : E) (r : E → ℝ) :
    watch f a (fun z => changeOf f w z*r (z+w)) =
      fun x => changeOf (smooth f a) w x * watch f a r (x+w) := by
  funext x
  rw [watch,watch,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [smul_eq_mul,← mul_assoc,j.change_post,smul_eq_mul,add_right_comm x w,mul_assoc]

variable [FiniteDimensional ℝ E]

theorem Ready.change_read (h : Ready l K H) (j : Jet f g H (2*K)) (w : E) (r : E → ℝ) :
    examine l f (fun z => changeOf f w z*r (z+w)) =
      fun x => changeOf (sweep l f) w x * examine l f r (x+w) := by
  induction l generalizing f g H r with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨hm,h₁,h₂⟩ := h.head j
    rw [examine,hm.change_watch,ih h₁ h₂]
    rfl

theorem Tray.change_read (h : Tray l f g H D) (w : E) (r : E → ℝ) :
    examine l f (fun z => changeOf f w z*r (z+w)) =
      fun x => changeOf (sweep l f) w x * examine l f r (x+w) :=
  (h.frame.ready h.jet h.small).change_read (h.jet.enlarge (by linarith only [h.jet.nn])) w r

end Exciton.Glaze
