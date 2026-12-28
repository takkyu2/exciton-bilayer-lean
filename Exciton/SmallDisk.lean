module

public import Exciton.LocalRatio

/-! One complex flux disk per finite box for all sufficiently large inverse temperatures. -/

@[expose] public section
noncomputable section
open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace Exciton
set_option backward.isDefEq.respectTransparency false

namespace EdgeLimit

open Cold Weak Magnet Filter Topology Metric
variable {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] {g : Net X E}
    {m : ℕ} {U β c : ℝ} {A B : E → ℝ} {z : ℂ}

theorem compact_force {I : Type} [Fintype I] [DecidableEq I] (P : Mat I) {d : ℝ} (hd : 0 < d)
    (hc : 0 < c) {f : ℂ → Mat I} (hf : Continuous f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X ∈ closedBall P d, ∀ z : ℂ, ‖z‖ ≤ c → ‖(X * f z).trace‖ ≤ C := by
  let F := fun p : Mat I × ℂ => ‖(p.1 * f p.2).trace‖
  have hF : Continuous F :=
    (continuous_fst.mul (hf.comp continuous_snd)).matrix_trace.norm
  have hk := (isCompact_closedBall P d).prod (isCompact_closedBall (0:ℂ) c)
  obtain ⟨p,_,he⟩ := hk.exists_isMaxOn
    ⟨(P,0),mem_closedBall_self hd.le,mem_closedBall_self hc.le⟩ hF.continuousOn
  refine ⟨F p,norm_nonneg _,fun X hx z hz => ?_⟩
  have hmem : (X,z) ∈ closedBall P d ×ˢ closedBall (0:ℂ) c := ⟨hx,by simpa using hz⟩
  exact he hmem

theorem tube_exists (h : Connected g U) (hm : m ≤ Fintype.card X)
    (A B : E → ℝ) : ∃ P : Mat (Sector X m),
    ∃ d > 0, ∃ r > 0, ∀ᶠ (β : ℝ) in atTop, ∀ z : ℂ, ‖z‖ ≤ r →
      near P d (exp (β • action g m U A B z)) := by
  let _ := fixed_nonempty hm
  let H₀ := H_hermitian g m U 0 0
  obtain ⟨P,hp,hl⟩ := at_bottom H₀ (simple h hm)
  rw [← action_zero h.proper m U A B] at hl
  exact ⟨P,many_powers (f:=action g m U A B) (e:=bottom H₀) hp (action_diff g m U A B).continuous hl⟩

theorem disk (h : Connected g U) (hm : m ≤ Fintype.card X)
    (A B : E → ℝ) :
    ∃ c > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ β : ℝ in atTop, ∀ z : ℂ, ‖z‖ ≤ c →
      DifferentiableAt ℂ (forceRatio g m U β A B) z ∧ ‖forceRatio g m U β A B z‖ ≤ C := by
  obtain ⟨P,d,hd,c,hc,hh⟩ := tube_exists h hm A B
  obtain ⟨C,hC,he⟩ := compact_force P hd hc (force_diff g m A B).continuous
  refine ⟨c,hc,C,hC,?_⟩
  filter_upwards [hh] with β hβ z hz
  have hne := hβ z hz
  refine ⟨ratio_diff (g:=g) (m:=m) (A:=A) (B:=B) (U:=U) (β:=β) (z:=z) hne.1,?_⟩
  rw [forceRatio,norm_neg]
  exact he _ hne.2 z hz

def smallForce (g : Net X E) (m : ℕ) (U c : ℝ) (A B : E → ℝ) (β : ℝ) (z : ℂ) :=
  forceRatio g m U β A B (z*c) * c

theorem small_real (h : Connected g U) (hm : m ≤ Fintype.card X)
    (hb : 0 < β) (c : ℝ) (A B : E → ℝ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => free g m U β ((x*c) • A) ((x*c) • B))
      (smallForce g m U c A B β x).re x := by
  have hx : HasDerivAt (fun t => t*c) c x := by simpa using (hasDerivAt_id' x).mul_const c
  simpa only [smallForce,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero,← Complex.ofReal_mul] using! (ratio_real h.proper hm U hb A B (x*c)).comp x hx

end EdgeLimit

end Exciton
