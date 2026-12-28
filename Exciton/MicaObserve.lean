module

public import Exciton.MicaMean

/-! Identification of the normalized observation with the unnormalized integral in the shift expansion. -/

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

theorem Mild.watch_integrates (j : Mild f g H D a) (ha : ‖a‖ = 1) (hr : Quiet r) (x : E) :
    Integrable (fun t : ℝ => shell f (x+t • a)*r (x+t • a)) := by
  have hh : ∀ t : ℝ, x+t • a = cap [a] x+(dot a x+t) • a := by
    intro t
    rw [cap_one,add_smul]
    abel
  simp only [grain_shift ha x _ f,mul_assoc]
  simp only [hh]
  have h : Integrable (fun t => grain f a (cap [a] x) t * r (cap [a] x+t • a)) :=
    (j.tail _).integrable (hr.slow ..)
  exact (h.comp_add_left (dot a x)).const_mul _

theorem Mild.watch_complete (j : Mild f g H D a) (ha : ‖a‖ = 1) (r : E → ℝ) (x : E) :
    (∫ t : ℝ, shell f (x+t • a)*r (x+t • a)) =
      shell (smooth f a) (cap [a] x) * watch f a r (cap [a] x) := by
  have hh (t : ℝ) : x+t • a = cap [a] x+(dot a x+t) • a := by
    rw [cap_one,add_smul]
    abel
  simp only [grain_shift ha x _ f,mul_assoc]
  simp only [hh]
  rw [integral_const_mul,integral_add_left_eq_self
    (fun t => grain f a (cap [a] x) t * r (cap [a] x+t • a)),watch_eq,shell,smooth,
    sub_neg_eq_add,Real.exp_add,Real.exp_log (j.mass_pos _),smul_eq_mul]
  simp only [smul_eq_mul,mul_assoc,mul_inv_cancel_left₀ (j.mass_pos _).ne']

variable [FiniteDimensional ℝ E]

theorem Ready.observe (h : Ready l K H) (j : Jet f g H (2*K)) (hr : Quiet r)
    (hl : Frame l) : Admits l (fun y => shell f y*r y) ∧
    ∀ x, pool l (fun y => shell f y*r y) x =
      shell (sweep l f) (cap l x) * examine l f r (cap l x) := by
  induction l generalizing f g H r with
  | nil => exact ⟨trivial,by simp only [pool,cap_empty,sweep,examine,implies_true]⟩
  | cons a l ih =>
    obtain ⟨ha,hc,hu⟩ := hl.cons
    obtain ⟨hm,h₁,h₂⟩ := h.head j
    obtain ⟨h₃,h₄⟩ := ih h₁ h₂ (hm.quiet hr) hu
    have he (b : E) (hb : b ∈ l) : cap [a] b = b := by
      rw [cap_one,hc _ hb,zero_smul,sub_zero]
    rw [Admits]
    refine ⟨⟨hm.watch_integrates ha hr,?_⟩,fun x => ?_⟩
    · simp only [hm.watch_complete ha]
      exact h₃.cap he
    rw [pool,sweep,examine]
    simp only [hm.watch_complete ha]
    rw [pool_cap he (fun z => shell (smooth f a) z*watch f a r z),h₄,hl.cap_step]

theorem Frame.observe (hl : Frame l) (j : Jet f g H D) (hd : D ≤ 1/16) (hr : Quiet r) :
    Admits l (fun y => shell f y*r y) ∧
    ∀ x, pool l (fun y => shell f y*r y) x =
      shell (sweep l f) (cap l x) * examine l f r (cap l x) :=
  (hl.ready j hd).observe (j.enlarge (by linarith only [j.nn])) hr hl

end Exciton.Glaze
